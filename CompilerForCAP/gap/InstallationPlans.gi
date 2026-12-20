# SPDX-License-Identifier: GPL-2.0-or-later

# A restricted source reader. Do not execute installers or helper functions.
BindGlobal( "CAP_JIT_INTERNAL_PLAN_CALL", function ( node )
    if IsBound( node.funcref ) and IsBound( node.funcref.gvar ) then return node.funcref.gvar; fi;
    return "";
end );

InstallGlobalFunction( CAP_JIT_INTERNAL_PLAN_SEQUENCE, function ( node )
    if StartsWith( node.type, "STAT_SEQ" ) then
        return Concatenation( List( node.statements, CAP_JIT_INTERNAL_PLAN_SEQUENCE ) );
    fi;
    return [ node ];
end );

# Recognize a test which accumulates failed checks and returns whether
# the collection is empty. The names of the helper and locals are immaterial.
BindGlobal( "CAP_JIT_INTERNAL_PLAN_REQUIREMENTS", function ( fn, values, env )
    local call, seq, st, slot, each, body, branch, collect, test, finish, index, input;
    call := CAP_JIT_INTERNAL_PLAN_CALL;
    seq := CAP_JIT_INTERNAL_PLAN_SEQUENCE;
    if fn.type <> "EXPR_FUNC" or fn.variadic or Length( values ) <> fn.narg then return fail; fi;
    st := seq( fn.stats );
    if Length( st ) <> 4 or st[1].type <> "STAT_ASS_LVAR" or st[1].lvar <= fn.narg
       or st[1].rhs <> rec( type := "EXPR_LIST", list := [] )
       or call( st[2] ) <> "Perform" or Length( st[2].args ) <> 2
       or st[2].args[1].type <> "EXPR_REF_LVAR" or st[2].args[1].lvar > fn.narg
       or st[3].type <> "STAT_IF" or Length( st[3].branches ) <> 1
       or st[4] <> rec( type := "STAT_RETURN_OBJ", obj := rec( type := "EXPR_TRUE" ) ) then return fail; fi;
    slot := st[1].lvar;
    input := values[st[2].args[1].lvar];
    each := st[2].args[2];
    if input.type <> "EXPR_LIST" or each.type <> "EXPR_FUNC" or each.narg <> 1 then return fail; fi;
    body := seq( each.stats );
    if Length( body ) <> 2 or body[2].type <> "STAT_RETURN_VOID" or body[1].type <> "STAT_IF"
       or Length( body[1].branches ) <> 1 then return fail; fi;
    branch := body[1].branches[1];
    collect := branch.body;
    if call( collect ) <> "Add" or collect.args <> [ rec( type := "EXPR_REF_HVAR", hvar := 65536 + slot ),
         rec( type := "EXPR_REF_LVAR", lvar := 1 ) ] or branch.condition.type <> "EXPR_NOT" then return fail; fi;
    test := branch.condition.op;
    if call( test ) <> "CanCompute" or Length( test.args ) <> 2 or test.args[2] <> collect.args[2]
       or test.args[1].type <> "EXPR_REF_HVAR" or QuoInt( test.args[1].hvar, 65536 ) <> 2 then return fail; fi;
    index := test.args[1].hvar mod 65536;
    branch := st[3].branches[1];
    finish := seq( branch.body );
    if branch.condition.type <> "EXPR_NOT" or call( branch.condition.op ) <> "IsEmpty"
       or branch.condition.op.args <> [ rec( type := "EXPR_REF_LVAR", lvar := slot ) ]
       or not ForAll( finish{[ 1 .. Length( finish ) - 1 ]}, x -> x.type = "STAT_INFO" )
       or Last( finish ) <> rec( type := "STAT_RETURN_OBJ", obj := rec( type := "EXPR_FALSE" ) )
       or not IsBound( env[index] ) then return fail; fi;
    return [ env[index], input.list ];
end );

InstallGlobalFunction( CAP_JIT_INTERNAL_PLAN_EXPRESSION, function ( x, env )
    local call, seq, expr, name, index, fn, test, pair, binary, target;
    call := CAP_JIT_INTERNAL_PLAN_CALL;
    seq := CAP_JIT_INTERNAL_PLAN_SEQUENCE;
    expr := y -> CAP_JIT_INTERNAL_PLAN_EXPRESSION( y, env );
    binary := rec( EXPR_AND := "all", EXPR_OR := "any", EXPR_EQ := "equal", EXPR_LE := "atMost" );
    if x.type = "EXPR_TRUE" then return true;
    elif x.type = "EXPR_FALSE" then return false;
    elif x.type in [ "EXPR_INT", "EXPR_STRING" ] then return x.value;
    elif x.type = "EXPR_REF_LVAR" and IsBound( env[x.lvar] ) then return env[x.lvar];
    elif IsBound( binary.(x.type) ) then
        return rec( kind := binary.(x.type), args := [ expr( x.left ), expr( x.right ) ] );
    elif x.type = "EXPR_NOT" then return rec( kind := "not", arg := expr( x.op ) );
    elif x.type in [ "EXPR_ISB_COMOBJ_NAME", "EXPR_ELM_COMOBJ_NAME" ] then
        return rec( kind := "field", target := expr( x.comobj ), field := x.name, presence := x.type = "EXPR_ISB_COMOBJ_NAME" );
    fi;
    name := call( x );
    if name = "IsBoundGlobal" and Length( x.args ) = 1 and x.args[1].type = "EXPR_STRING" then
        return rec( kind := "symbol", symbol := x.args[1].value );
    elif IsBound( x.funcref ) and call( x.funcref ) = "ValueGlobal" and Length( x.funcref.args ) = 1
         and x.funcref.args[1].type = "EXPR_STRING" and Length( x.args ) = 1 then
        return rec( kind := "query", query := x.funcref.args[1].value, target := expr( x.args[1] ) );
    fi;
    pair := fail;
    if name = "ForAll" and Length( x.args ) = 2 and x.args[1].type = "EXPR_LIST" and x.args[2].type = "EXPR_FUNC" then
        fn := x.args[2];
        test := seq( fn.stats );
        if fn.narg = 1 and Length( test ) = 1 and test[1].type = "STAT_RETURN_OBJ" then
            test := test[1].obj;
            if call( test ) = "CanCompute" and Length( test.args ) = 2 and test.args[1].type = "EXPR_REF_HVAR"
               and QuoInt( test.args[1].hvar, 65536 ) = 1 and test.args[2] = rec( type := "EXPR_REF_LVAR", lvar := 1 ) then
                index := test.args[1].hvar mod 65536;
                if IsBound( env[index] ) then pair := [ env[index], x.args[1].list ]; fi;
            fi;
        fi;
    elif IsBound( x.funcref ) and x.funcref.type = "EXPR_REF_LVAR" and IsBound( env[x.funcref.lvar] ) then
        fn := env[x.funcref.lvar];
        if IsRecord( fn ) and IsBound( fn.helper ) then
            pair := CAP_JIT_INTERNAL_PLAN_REQUIREMENTS( fn.helper, x.args, env );
        fi;
    fi;
    if pair <> fail and ForAll( pair[2], a -> a.type = "EXPR_STRING" and IsBound( CAP_INTERNAL_METHOD_NAME_RECORD.(a.value) ) ) then
        return rec( kind := "all", args := List( pair[2], a -> rec( kind := "canCompute", target := pair[1], operation := a.value ) ) );
    elif name in [ "CanCompute", "OperationWeight" ] and Length( x.args ) = 2 and x.args[2].type = "EXPR_STRING"
         and IsBound( CAP_INTERNAL_METHOD_NAME_RECORD.(x.args[2].value) ) then
        target := rec( kind := "canCompute", target := expr( x.args[1] ), operation := x.args[2].value );
        if name = "OperationWeight" then target.kind := "weight"; fi;
        return target;
    elif name = "IsIdenticalObj" and Length( x.args ) = 2 then return rec( kind := "identical", args := List( x.args, expr ) );
    elif name = "UnderlyingCategory" and Length( x.args ) = 1 and expr( x.args[1] ) = rec( kind := "self" ) then
        return rec( kind := "base" );
    elif name <> "" and Length( x.args ) = 1 and IsBoundGlobal( name ) and
         ( IsFilter( ValueGlobal( name ) ) or name in [ "CommutativeSemiringOfLinearCategory", "RangeCategoryOfHomomorphismStructure", "CapCategory", "DistinguishedObjectOfHomomorphismStructure" ] ) then
        return rec( kind := "query", query := name, target := expr( x.args[1] ) );
    fi;
    return rec( kind := "unknown", reason := x.type );
end );

BindGlobal( "CAP_JIT_INTERNAL_READ_PLAN", function ( path, properties )
    local call, seq, expr, top, defs, roots, scan, rows, valid, self, install, block, item, vocabulary, initial;
    vocabulary := Set( Filtered( Concatenation( CAP_INTERNAL_CATEGORICAL_PROPERTIES_LIST ), x -> x <> fail ) );
    call := CAP_JIT_INTERNAL_PLAN_CALL;
    seq := CAP_JIT_INTERNAL_PLAN_SEQUENCE;
    expr := CAP_JIT_INTERNAL_PLAN_EXPRESSION;
    top := SYNTAX_TREE( ReadAsFunction( path ) );
    defs := rec();
    roots := [];
    self := rec( kind := "self" );
    scan := function ( x )
        local k, body, slot;
        if IsRecord( x ) then
            if call( x ) = "InstallGlobalFunction" and IsBound( x.args[1].gvar ) then
                defs.(x.args[1].gvar) := x.args[2];
            elif call( x ) = "FunctionWithNamedArguments" and Last( x.args ).type = "EXPR_FUNC" then
                body := seq( Last( x.args ).stats );
                for k in body do
                    if k.type = "STAT_ASS_LVAR" and call( k.rhs ) = "CreateCapCategory" then
                        slot := rec( type := "EXPR_REF_LVAR", lvar := k.lvar );
                        if ForAny( body, s -> call( s ) = "SetUnderlyingCategory" and s.args[1] = slot ) then
                            Add( roots, rec( fn := Last( x.args ), slot := slot,
                                calls := Filtered( body, s -> call( s ) <> "" and s.args = [ slot ] ) ) );
                        fi;
                    fi;
                od;
            fi;
            for k in RecNames( x ) do scan( x.(k) ); od;
        elif IsList( x ) and not IsString( x ) then
            for k in x do scan( k ); od;
        fi;
    end;
    scan( top );
    if Length( roots ) <> 1 then return fail; fi;
    rows := [];
    valid := true;
    block := function ( body, env, guards, route )
        local s, name, op, weight, old, arms, b, test, copy, prior, k, v, alt;
        for s in seq( body ) do
            name := call( s );
            if s.type = "STAT_ASS_LVAR" then
                if properties and call( s.rhs ) = "CreateCapCategory" and IsEmpty( route ) and s.lvar = roots[1].slot.lvar then
                    env[s.lvar] := self;
                elif s.rhs.type = "EXPR_FUNC" then
                    env[s.lvar] := rec( helper := s.rhs );
                else
                    env[s.lvar] := expr( s.rhs, env );
                fi;
            elif StartsWith( s.type, "STAT_IF" ) then
                arms := [];
                prior := [];
                for b in s.branches do
                    test := expr( b.condition, env );
                    copy := ShallowCopy( env );
                    block( b.body, copy, Concatenation( guards, prior, [ test ] ), route );
                    Add( arms, [ test, copy ] );
                    Add( prior, rec( kind := "not", arg := test ) );
                od;
                # Preserve ordered branching for locals read by subsequent guards.
                for k in Union( List( arms, a -> PositionsBound( a[2] ) ) ) do
                    old := rec( kind := "unknown", reason := "unbound" );
                    if IsBound( env[k] ) then old := env[k]; fi;
                    v := old;
                    for alt in Reversed( arms ) do
                        if IsBound( alt[2][k] ) then copy := alt[2][k]; else copy := old; fi;
                        if alt[1] = true then v := copy;
                        elif copy <> v then v := rec( kind := "choose", args := [ alt[1], copy, v ] );
                        fi;
                    od;
                    env[k] := v;
                od;
            elif name = "SetRangeCategoryOfHomomorphismStructure" and expr( s.args[1], env ) = self
                 and s.args[2].type = "EXPR_REF_LVAR" then
                # Use the range already configured by the constructor, never
                # instantiate the category expression assigned to this slot.
                env[s.args[2].lvar] := rec( kind := "query", query := "RangeCategoryOfHomomorphismStructure", target := self );
            elif name <> "" and Length( s.args ) > 0 and expr( s.args[1], env ) = self then
                if IsBound( defs.(name) ) and Length( s.args ) = 1 then
                    if name in route then valid := false; return; fi;
                    block( defs.(name).stats, [ self ], guards, Concatenation( route, [ name ] ) );
                elif properties and StartsWith( name, "SetIs" ) and Length( s.args ) = 2 then
                    op := name{[ 4 .. Length( name ) ]};
                    if op in vocabulary then
                        Add( rows, rec( property := op, value := expr( s.args[2], env ),
                            guard := rec( kind := "all", args := guards ) ) );
                    fi;
                elif not properties and StartsWith( name, "Add" ) and Length( name ) > 3 then
                    op := name{[ 4 .. Length( name ) ]};
                    if not IsBound( CAP_INTERNAL_METHOD_NAME_RECORD.(op) ) then continue; fi;
                    if not Length( s.args ) in [ 2, 3 ] then valid := false; return; fi;
                    weight := -1;
                    if Length( s.args ) = 3 then
                        if s.args[3].type <> "EXPR_INT" then valid := false; return; fi;
                        weight := s.args[3].value;
                    fi;
                    Add( rows, rec( operation := op, site := Length( rows ) + 1,
                        guard := rec( kind := "all", args := guards ), weight := weight ) );
                fi;
            fi;
        od;
    end;
    if properties then
        initial := [];
        for item in seq( roots[1].fn.stats ) do
            if call( item ) = "SetUnderlyingCategory" and item.args[1] = roots[1].slot
               and item.args[2].type = "EXPR_REF_LVAR" and item.args[2].lvar <= roots[1].fn.narg then
                initial[item.args[2].lvar] := rec( kind := "base" );
            fi;
        od;
        if Length( PositionsBound( initial ) ) <> 1 then return fail; fi;
        block( roots[1].fn.stats, initial, [], [] );
        if not valid then return fail; fi;
        return rows;
    fi;
    for item in roots[1].calls do
        install := call( item );
        if IsBound( defs.(install) ) then block( defs.(install).stats, [ self ], [], [ install ] ); fi;
    od;
    if not valid or IsEmpty( rows ) then return fail; fi;
    return rows;
end );

InstallGlobalFunction( CapJitInstallationPlan, path -> CAP_JIT_INTERNAL_READ_PLAN( path, false ) );

InstallGlobalFunction( CapJitPropertyPlan, path -> CAP_JIT_INTERNAL_READ_PLAN( path, true ) );

InstallGlobalFunction( CapJitEvaluateInstallationGuard, function ( condition, receiver, base )
    local evaluate, answer;
    evaluate := function ( node )
        local k, a, b, x, f;
        if not IsRecord( node ) then return node; fi;
        if not IsBound( node.kind ) then return fail; fi;
        k := node.kind;
        if k = "self" then return receiver;
        elif k = "base" then return base;
        elif k = "all" or k = "any" then
            for x in node.args do
                a := evaluate( x );
                if a = fail then return fail; fi;
                if k = "all" and not a then return false; fi;
                if k = "any" and a then return true; fi;
            od;
            return k = "all";
        elif k = "not" then
            a := evaluate( node.arg );
            if a = fail then return fail; fi;
            return not a;
        elif k = "choose" then
            a := evaluate( node.args[1] );
            if a = fail then return fail; fi;
            if a then return evaluate( node.args[2] ); fi;
            return evaluate( node.args[3] );
        elif k in [ "identical", "equal", "atMost" ] then
            a := evaluate( node.args[1] );
            b := evaluate( node.args[2] );
            if a = fail or b = fail then return fail; fi;
            if k = "identical" then return IsIdenticalObj( a, b );
            elif k = "equal" then return a = b;
            else return a <= b;
            fi;
        elif k = "symbol" then return IsBoundGlobal( node.symbol );
        elif IsBound( node.target ) then
            a := evaluate( node.target );
            if a = fail then return fail; fi;
            if k = "query" and IsBoundGlobal( node.query ) then
                f := ValueGlobal( node.query );
                if IsFilter( f ) or node.query in [ "CommutativeSemiringOfLinearCategory", "RangeCategoryOfHomomorphismStructure", "CapCategory", "DistinguishedObjectOfHomomorphismStructure" ] then
                    return f( a );
                fi;
            elif k = "field" then
                if node.presence then return IsBound( a!.(node.field) ); fi;
                if IsBound( a!.(node.field) ) then return a!.(node.field); fi;
            elif k = "canCompute" then return CanCompute( a, node.operation );
            elif k = "weight" then return OperationWeight( a, node.operation );
            fi;
        fi;
        return fail;
    end;
    answer := evaluate( condition );
    if answer = true or answer = false then return answer; fi;
    return fail;
end );

InstallGlobalFunction( CapJitDerivationPlan, function ()
    local graph, operations, ordinary, describe, bundle;
    graph := CAP_INTERNAL_DERIVATION_GRAPH;
    operations := SortedList( Operations( graph ) );
    # Keep CAP's relative order within each target for equal-weight choices.
    ordinary := Concatenation( List( operations, name -> DerivationsOfOperation( graph, name ) ) );
    describe := function ( d )
        local dependencies, x, getter, f, predicate;
        dependencies := [];
        for x in UsedOperationsWithMultiplesAndCategoryGetters( d ) do
            if x[3] = fail then getter := "self";
            elif IsAttribute( x[3] ) then getter := NameFunction( x[3] );
            else getter := "callback";
            fi;
            Add( dependencies, rec( operation := x[1], multiplicity := x[2], category := getter ) );
        od;
        f := CategoryFilter( d );
        if IsIdenticalObj( f, IsCapCategory ) then predicate := "any";
        elif IsFilter( f ) then predicate := NameFunction( f );
        else predicate := "callback";
        fi;
        return rec( operation := TargetOperation( d ), cost := AdditionalWeight( d ),
                    dependencies := dependencies, predicate := predicate );
    end;
    bundle := function ( b )
        return rec( eligibility := describe( b.dummy_derivation ), absent := ShallowCopy( b.cannot_compute ),
                    beforeInstall := b.function_called_before_installation <> false,
                    outputs := List( b.derivations, describe ) );
    end;
    return rec( operations := operations, ordinary := List( ordinary, describe ),
                final := List( CAP_INTERNAL_FINAL_DERIVATION_LIST, bundle ) );
end );

# Only the exporter inspects GAP filter metadata. No flag numbers, filter
# intersections or method dispatch tables form part of the interchange data.
BindGlobal( "CAP_JIT_INTERNAL_CATEGORY_CONDITION", function ( d )
    local f, atom, tree, env, lower, st, expr;
    f := CategoryFilter( d );
    if IsFilter( f ) then
        atom := function ( i )
            local a, n;
            a := FILTERS[i];
            if IsIdenticalObj( a, IsCapCategory ) then return true; fi;
            n := NameFunction( a );
            if not IsBoundGlobal( n ) or not IsIdenticalObj( ValueGlobal( n ), a ) then
                return rec( kind := "unknown", reason := n );
            fi;
            return rec( kind := "query", query := n, target := rec( kind := "self" ) );
        end;
        return rec( kind := "all", args := List( TRUES_FLAGS( FLAGS_FILTER( f ) ), atom ) );
    fi;
    tree := SYNTAX_TREE( f );
    if tree.narg <> 1 or tree.variadic then return rec( kind := "unknown", reason := "arity" ); fi;
    env := [ rec( kind := "self" ) ];
    expr := x -> CAP_JIT_INTERNAL_PLAN_EXPRESSION( x, env );
    st := CAP_JIT_INTERNAL_PLAN_SEQUENCE( tree.stats );
    lower := function ( i )
        local x, b, test, result;
        if i > Length( st ) then return rec( kind := "unknown", reason := "missing return" ); fi;
        x := st[i];
        if x.type = "STAT_RETURN_OBJ" then return expr( x.obj );
        elif x.type = "STAT_ASS_LVAR" then
            env[x.lvar] := expr( x.rhs );
            return lower( i + 1 );
        elif x.type = "STAT_IF" and Length( x.branches ) = 1 then
            b := x.branches[1];
            if b.body.type = "STAT_RETURN_OBJ" then
                test := expr( b.condition );
                result := expr( b.body.obj );
                return rec( kind := "choose", args := [ test, result, lower( i + 1 ) ] );
            fi;
        fi;
        return rec( kind := "unknown", reason := x.type );
    end;
    return lower( 1 );
end );

InstallGlobalFunction( CapJitMathematicalPlan, function ()
    local props, flags, combine, premises, imp, p, q, rules, graph, edges;
    props := Set( Filtered( Concatenation( CAP_INTERNAL_CATEGORICAL_PROPERTIES_LIST ), x -> x <> fail ) );
    flags := n -> FLAGS_FILTER( ValueGlobal( n ) );
    combine := ns -> Iterated( Concatenation( [ FLAGS_FILTER( IsCapCategory ) ], List( ns, flags ) ), AND_FLAGS );
    premises := Concatenation( [ [] ], List( props, n -> [ n ] ) );
    # Keep a conjunction only when its full premise follows from those
    # positive properties. Dropping an unrelated guard would be unsound.
    for imp in IMPLICATIONS_COMPOSED do
        p := Filtered( props, n -> IS_SUBSET_FLAGS( imp[2], flags( n ) ) );
        if Length( p ) > 1 and IS_SUBSET_FLAGS( combine( p ), imp[2] ) and not p in premises then
            Add( premises, p );
        fi;
    od;
    rules := [];
    for p in premises do
        imp := WITH_IMPS_FLAGS( combine( p ) );
        q := Filtered( props, n -> not n in p and IS_SUBSET_FLAGS( imp, flags( n ) ) );
        if not IsEmpty( q ) then Add( rules, rec( premises := p, conclusions := q ) ); fi;
    od;
    graph := CAP_INTERNAL_DERIVATION_GRAPH;
    edges := Concatenation( List( SortedList( Operations( graph ) ), n -> DerivationsOfOperation( graph, n ) ) );
    return rec( properties := props, testers := List( props, n -> NameFunction( Tester( ValueGlobal( n ) ) ) ),
                implications := rules, ordinary := List( edges, CAP_JIT_INTERNAL_CATEGORY_CONDITION ),
                final := List( CAP_INTERNAL_FINAL_DERIVATION_LIST, b -> CAP_JIT_INTERNAL_CATEGORY_CONDITION( b.dummy_derivation ) ) );
end );
