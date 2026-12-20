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

# Classify by the declared GAP object. Verify the tester identity before
# treating a Has... name as a test of knowledge or attribute presence.
BindGlobal( "CAP_JIT_INTERNAL_REQUIREMENT", function ( f )
    local n, base, a;
    n := NameFunction( f );
    if not IsBoundGlobal( n ) or not IsIdenticalObj( f, ValueGlobal( n ) ) then
        return rec( kind := "unknown", fact := n );
    elif IsProperty( f ) then return rec( kind := "mathematical", fact := n );
    elif StartsWith( n, "Has" ) and Length( n ) > 3 then
        base := n{[ 4 .. Length( n ) ]};
        if IsBoundGlobal( base ) then
            a := ValueGlobal( base );
            if ( IsAttribute( a ) or IsProperty( a ) ) and IsIdenticalObj( Tester( a ), f ) then
                if IsProperty( a ) then return rec( kind := "known", fact := base ); fi;
                return rec( kind := "attribute", fact := base );
            fi;
        fi;
    fi;
    if IsCategory( f ) or IsRepresentation( f ) then return rec( kind := "structural", fact := n ); fi;
    return rec( kind := "unknown", fact := n );
end );

BindGlobal( "CAP_JIT_INTERNAL_SPLIT_FLAGS", function ( flags )
    local atoms;
    atoms := List( TRUES_FLAGS( flags ), i -> CAP_JIT_INTERNAL_REQUIREMENT( FILTERS[i] ) );
    # Positive property flags include the tester. A bare tester remains.
    return Filtered( atoms, a -> a.kind <> "known" or not ForAny( atoms,
        b -> b.kind = "mathematical" and b.fact = a.fact ) );
end );

InstallGlobalFunction( CapJitArgumentRequirements, function ( filters )
    return List( filters, f -> CAP_JIT_INTERNAL_SPLIT_FLAGS( FLAGS_FILTER( f ) ) );
end );

InstallGlobalFunction( CapJitMethodPrerequisites, function ( operation, arity )
    local rows, m, row, path;
    rows := [];
    for m in MethodsOperation( operation, arity ) do
        row := rec( arguments := List( m.argFilt, CAP_JIT_INTERNAL_SPLIT_FLAGS ),
                    supportedFamily := IsIdenticalObj( m.famPred, RETURN_TRUE ) );
        if IsBound( m.location ) and IsList( m.location ) and Length( m.location ) >= 2 and IsString( m.location[1] ) then
            path := SplitString( m.location[1], "/" );
            row.source := JoinStringsWithSeparator( path{[ Maximum( 1, Length( path ) - 2 ) .. Length( path ) ]}, "/" );
            row.line := m.location[2];
        fi;
        Add( rows, row );
    od;
    return rows;
end );

InstallGlobalFunction( CapJitConstructorChecks, function ( fn, offset )
    local call, seq, lists, checks, emit, s;
    if IsFunction( fn ) then fn := SYNTAX_TREE( fn ); fi;
    call := CAP_JIT_INTERNAL_PLAN_CALL;
    seq := CAP_JIT_INTERNAL_PLAN_SEQUENCE;
    lists := [];
    checks := [];
    emit := function ( st, loop )
        local b, failure, test, x, effect, op, names, n, item, f, argIndex;
        if st.type <> "STAT_IF" or Length( st.branches ) <> 1 then return; fi;
        b := st.branches[1];
        if b.condition.type <> "EXPR_NOT" then return; fi;
        failure := First( seq( b.body ), a -> true );
        if failure = fail then return; fi;
        if call( failure ) = "Error" then effect := "error";
        elif failure = rec( type := "STAT_RETURN_OBJ", obj := rec( type := "EXPR_REF_GVAR", gvar := "TRY_NEXT_METHOD" ) ) then
            effect := "next";
        else return; fi;
        test := b.condition.op;
        op := call( test );
        if op = "" or IsEmpty( test.args ) or test.args[1].type <> "EXPR_REF_LVAR" then return; fi;
        argIndex := test.args[1].lvar;
        if argIndex <= offset or argIndex > fn.narg then return; fi;
        if op = "CanCompute" and Length( test.args ) = 2 then
            x := test.args[2];
            if loop = fail and x.type = "EXPR_STRING" then names := [ x.value ];
            elif loop <> fail and x = loop.variable and loop.collection.type = "EXPR_REF_LVAR"
                 and IsBound( lists[loop.collection.lvar] ) then names := lists[loop.collection.lvar];
            else return; fi;
            for n in names do
                Add( checks, rec( kind := "capability", fact := n, argument := argIndex - offset, effect := effect ) );
            od;
        elif loop = fail and Length( test.args ) = 1 and IsBoundGlobal( op ) then
            f := ValueGlobal( op );
            if IsFilter( f ) then item := CAP_JIT_INTERNAL_REQUIREMENT( f );
            elif IsAttribute( f ) then item := rec( kind := "state", fact := op );
            else return; fi;
            item.argument := argIndex - offset;
            item.effect := effect;
            Add( checks, item );
        fi;
    end;
    for s in seq( fn.stats ) do
        if s.type = "STAT_ASS_LVAR" then
            Unbind( lists[s.lvar] );
            if s.rhs.type = "EXPR_LIST" and ForAll( s.rhs.list, a -> a.type = "EXPR_STRING" ) then
                lists[s.lvar] := List( s.rhs.list, a -> a.value );
            fi;
        elif s.type = "STAT_FOR" and Length( s.body ) = 1 then
            emit( s.body[1], s );
        elif s.type = "STAT_RETURN_OBJ" or s.type = "STAT_RETURN_VOID" then break;
        else emit( s, fail ); fi;
    od;
    return checks;
end );
