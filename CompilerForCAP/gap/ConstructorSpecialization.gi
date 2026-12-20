# SPDX-License-Identifier: GPL-2.0-or-later

InstallGlobalFunction( CapJitConstructorTraits, function ( names )
    local props, known, entries, n, flags, implied;
    props := Set( Filtered( Concatenation( CAP_INTERNAL_CATEGORICAL_PROPERTIES_LIST ), x -> x <> fail ) );
    known := Filtered( Set( names ), s -> IsBoundGlobal( s ) and IsFilter( ValueGlobal( s ) ) );
    entries := rec();
    implied := s -> IS_SUBSET_FLAGS( flags, FLAGS_FILTER( ValueGlobal( s ) ) );
    for n in known do
        flags := WITH_IMPS_FLAGS( FLAGS_FILTER( ValueGlobal( n ) ) );
        entries.(n) := rec( properties := Filtered( props, implied ), traits := Filtered( known, implied ) );
    od;
    return rec( entries := entries, unavailable := Difference( Set( names ), known ) );
end );

# Slice only the arguments of a forwarding call. Local assignment order
# matters. Preserve both arms of a choice instead of running the branch.
BindGlobal( "CAP_JIT_INTERNAL_FORWARDING_STEP", function ( fn, destination )
    local call, seq, plain, named, offset, body, lower, lookup, stmt, step, i, node;
    call := CAP_JIT_INTERNAL_PLAN_CALL;
    seq := CAP_JIT_INTERNAL_PLAN_SEQUENCE;
    plain := function ( x )
        if x.type = "EXPR_FUNCCALL_OPTS" then return x.call; fi;
        return x;
    end;
    named := call( fn ) = "FunctionWithNamedArguments";
    offset := 0;
    if named then fn := Last( fn.args ); offset := 1; fi;
    if fn.type = "EXPR_REF_GVAR" then return rec( kind := "alias", callee := fn.gvar ); fi;
    if fn.type <> "EXPR_FUNC" then return rec( kind := "unknown" ); fi;
    body := seq( fn.stats );
    lookup := function ( slot, preceding )
        local j, s, b, values, a;
        for j in Reversed( [ 1 .. Length( preceding ) ] ) do
            s := preceding[j];
            if s.type = "STAT_ASS_LVAR" and s.lvar = slot then
                return lower( s.rhs, preceding{[ 1 .. j - 1 ]} );
            elif StartsWith( s.type, "STAT_IF" ) then
                values := [];
                for b in s.branches do
                    a := Filtered( seq( b.body ), t -> t.type = "STAT_ASS_LVAR" and t.lvar = slot );
                    if not IsEmpty( a ) then Add( values, Last( a ).rhs ); fi;
                od;
                if not IsEmpty( values ) then
                    if s.type <> "STAT_IF_ELSE" or Length( values ) <> 2 or Length( s.branches ) <> 2 then
                        return rec( kind := "unknown" );
                    fi;
                    return rec( kind := "choose", args := List( Concatenation(
                        [ s.branches[1].condition ], values ), t -> lower( t, preceding{[ 1 .. j - 1 ]} ) ) );
                fi;
            fi;
        od;
        if slot <= offset or slot > fn.narg then return rec( kind := "unknown" ); fi;
        if fn.variadic and slot = fn.narg then return rec( kind := "rest", index := slot - offset ); fi;
        return rec( kind := "argument", index := slot - offset );
    end;
    lower := function ( x, preceding )
        local y, n, result, pair, arg;
        y := plain( x );
        n := call( y );
        arg := a -> lower( a, preceding );
        if y.type = "EXPR_REF_LVAR" then return lookup( y.lvar, preceding );
        elif y.type = "EXPR_FUNC" then return rec( kind := "function" );
        elif y.type = "EXPR_REF_GVAR" and IsBoundGlobal( y.gvar ) and IsFilter( ValueGlobal( y.gvar ) ) then
            return rec( kind := "type", traits := CapJitConstructorTraits( [ y.gvar ] ).entries.(y.gvar).properties );
        elif n = "CallFuncList" and Length( y.args ) = 2 and IsBound( y.args[1].gvar )
             and call( y.args[2] ) = "Concatenation" and Length( y.args[2].args ) = 2
             and y.args[2].args[1].type = "EXPR_LIST" then
            return rec( kind := "call", callee := y.args[1].gvar, args := List( y.args[2].args[1].list, arg ),
                        spread := arg( y.args[2].args[2] ) );
        elif n = "" then return rec( kind := "unknown" );
        elif IsBoundGlobal( n ) and IsFilter( ValueGlobal( n ) ) and Length( y.args ) = 1 then
            return rec( kind := "test", trait := n, target := arg( y.args[1] ) );
        fi;
        result := rec( kind := "call", callee := n, args := List( y.args, arg ) );
        if IsBound( x.opts ) then
            if x.opts.type <> "EXPR_REC" then return rec( kind := "unknown" ); fi;
            for pair in x.opts.keyvalue do
                if pair.key = "category_filter" then result.output := arg( pair.value ); fi;
            od;
        fi;
        return result;
    end;
    for i in [ 1 .. Length( body ) ] do
        stmt := body[i];
        if stmt.type = "STAT_RETURN_OBJ" then node := stmt.obj;
        elif stmt.type = "STAT_ASS_LVAR" and call( plain( stmt.rhs ) ) = destination then
            node := stmt.rhs;
        else continue; fi;
        step := lower( node, body{[ 1 .. i - 1 ]} );
        return step;
    od;
    return rec( kind := "unknown" );
end );

InstallGlobalFunction( CapJitConstructorOverloads, function ( paths, operation, constructor )
    local call, seq, route, defs, methods, rejected, path, source, s, n, lists, m,
          signature, traits, implies, todo, steps, next, visit, i;
    call := CAP_JIT_INTERNAL_PLAN_CALL;
    seq := CAP_JIT_INTERNAL_PLAN_SEQUENCE;
    route := fn -> CAP_JIT_INTERNAL_FORWARDING_STEP( fn, constructor );
    defs := rec();
    methods := [];
    rejected := [];
    if IsString( paths ) then paths := [ paths ]; fi;
    for path in paths do
        source := ReadAsFunction( path );
        if source = fail then return fail; fi;
        for s in seq( SYNTAX_TREE( source ).stats ) do
            n := call( s );
            if n = "InstallGlobalFunction" and IsBound( s.args[1].gvar ) then
                defs.(s.args[1].gvar) := s.args[2];
            elif n = "BindGlobal" and s.args[1].type = "EXPR_STRING" then
                defs.(s.args[1].value) := s.args[2];
            elif StartsWith( n, "Install" ) and Length( s.args ) > 0 and
                 IsBound( s.args[1].gvar ) and s.args[1].gvar = operation then
                lists := Filtered( s.args, a -> a.type = "EXPR_LIST" );
                if not n in [ "InstallMethod", "InstallOtherMethod", "InstallMethodWithCache" ]
                   or Length( lists ) <> 1 or not IsIdenticalObj( lists[1], s.args[Length( s.args ) - 1] )
                   or not ForAll( lists[1].list, a -> a.type = "EXPR_REF_GVAR" ) then
                    Add( rejected, n );
                    continue;
                fi;
                signature := List( lists[1].list, a -> a.gvar );
                Add( methods, rec( signature := signature, step := route( Last( s.args ) ) ) );
            fi;
        od;
    od;
    traits := CapJitConstructorTraits( Concatenation( List( methods, a -> a.signature ) ) );
    if not IsEmpty( traits.unavailable ) then return fail; fi;
    implies := function ( a, b )
        return Length( a ) = Length( b ) and ForAll( [ 1 .. Length( a ) ],
                 j -> b[j] in traits.entries.(a[j]).traits );
    end;
    todo := [];
    steps := rec();
    visit := function ( x )
        local key;
        if IsRecord( x ) then
            if IsBound( x.callee ) and not x.callee in [ operation, constructor ] and
               IsBound( defs.(x.callee) ) and not IsBound( steps.(x.callee) ) then
                AddSet( todo, x.callee );
            fi;
            for key in RecNames( x ) do visit( x.(key) ); od;
        elif IsList( x ) and not IsString( x ) then Perform( x, visit ); fi;
    end;
    for m in methods do
        m.dominates := Filtered( [ 1 .. Length( methods ) ],
            i -> implies( m.signature, methods[i].signature ) and not implies( methods[i].signature, m.signature ) );
        visit( m.step );
    od;
    while not IsEmpty( todo ) do
        next := Remove( todo );
        steps.(next) := route( defs.(next) );
        visit( steps.(next) );
    od;
    return rec( operation := operation, constructor := constructor, methods := methods,
                steps := steps, rejected := rejected );
end );
