# SPDX-License-Identifier: GPL-2.0-or-later
BindGlobal( "CAP_JIT_INTERNAL_CATEGORY_SERIAL", rec( next := 0 ) );

InstallGlobalFunction( CapJitCategoryParameter, function ( )
    local state;
    state := CAP_JIT_INTERNAL_CATEGORY_SERIAL;
    state.next := state.next + 1;
    return Immutable( rec( serial := state.next ) );
end );

InstallGlobalFunction( CapJitTypeOverCategoryParameter, function ( role, parameter )
    local t, element;
    if not IsRecord( parameter ) or not IsBound( parameter.serial ) then return fail; fi;
    if role in [ "object_datum", "morphism_datum" ] and IsBound( parameter.(role) ) then
        return parameter.(role);
    elif role in [ "category", "object", "morphism", "twocell" ] then
        t := CAP_INTERNAL_GET_DATA_TYPE_FROM_STRING( role, false );
        t.category := false;
        t.category_parameter := parameter;
        return t;
    elif role in [ "list_of_objects", "list_of_morphisms", "list_of_twocells", "list_of_lists_of_morphisms" ] then
        if role = "list_of_lists_of_morphisms" then
            element := "list_of_morphisms";
        else
            element := role{[ 9 .. Length( role ) - 1 ]};
        fi;
        return CapJitDataTypeOfListOf( CapJitTypeOverCategoryParameter( element, parameter ) );
    elif role in [ "bool", "integer", "list_of_integers", "arbitrary_list", "nonneg_integer_or_infinity" ] then
        return CAP_INTERNAL_GET_DATA_TYPE_FROM_STRING( role, false );
    fi;
    return fail;
end );

InstallGlobalFunction( CAP_JIT_INTERNAL_PARAMETER_OF_TYPE, function ( t )
    while IsRecord( t ) and IsBound( t.element_type ) do t := t.element_type; od;
    if IsRecord( t ) and IsBound( t.category_parameter ) then return t.category_parameter; fi;
    return fail;
end );

# Use the known instance only to select a signature by its filters.
# The result is derived syntactically, without calling the signature.
BindGlobal( "CAP_JIT_INTERNAL_CONTEXT_PROJECTION", function ( name, types, parameter, context )
    local index, filters, t, role, sigs, fn, tree, call, arg, roles, projection, target, foreign, guard, layers, result;
    index := PositionProperty( context, x -> x.parameter = parameter );
    if index = fail or not IsBound( types[1].category_parameter ) then return fail; fi;
    filters := [];
    foreign := false;
    for t in types do
        if IsBound( t.category_parameter ) then
            target := First( context, x -> x.parameter = t.category_parameter );
            if target = fail then return fail; fi;
            role := First( [ "category", "object", "morphism", "twocell" ],
                r -> t = CapJitTypeOverCategoryParameter( r, target.parameter ) );
            if role = fail then return fail; fi;
            if IsBound( target.filters ) then
                Add( filters, target.filters[Position( [ "category", "object", "morphism", "twocell" ], role )] );
            else
                Add( filters, CAP_INTERNAL_GET_DATA_TYPE_FROM_STRING( role, target.cat ).filter );
            fi;
        else
            Add( filters, t.filter );
        fi;
        if CAP_JIT_INTERNAL_PARAMETER_OF_TYPE( t ) <> fail and CAP_JIT_INTERNAL_PARAMETER_OF_TYPE( t ) <> parameter then
            foreign := true;
        fi;
    od;
    if not IsBound( CAP_JIT_INTERNAL_TYPE_SIGNATURES.(name) ) then return fail; fi;
    sigs := Filtered( CAP_JIT_INTERNAL_TYPE_SIGNATURES.(name), s -> IsSpecializationOfFilterList( s[1], filters ) );
    if Length( sigs ) <> 1 then return fail; fi;
    fn := sigs[1][2];
    if not foreign and fn in [ rec( filter := IsInt ), rec( filter := IsBool ) ] then return fn; fi;
    if not IsFunction( fn ) or IsOperation( fn ) or IsKernelFunction( fn ) or NumberArgumentsFunction( fn ) <> 1 then return fail; fi;
    tree := SYNTAX_TREE( fn );
    if not IsBound( tree.stats.statements ) or not Length( tree.stats.statements ) in [ 1, 2 ]
       or Last( tree.stats.statements ).type <> "STAT_RETURN_OBJ" then return fail; fi;
    call := Last( tree.stats.statements ).obj;
    layers := 0;
    while IsBound( context[index].filters ) and call.type = "EXPR_FUNCCALL_1ARGS"
          and call.funcref.type = "EXPR_REF_GVAR" and call.funcref.gvar = "CapJitDataTypeOfListOf" do
        layers := layers + 1;
        call := call.args[1];
    od;
    roles := rec( CapJitDataTypeOfCategory := "category", CapJitDataTypeOfObjectOfCategory := "object",
                  CapJitDataTypeOfMorphismOfCategory := "morphism", CapJitDataTypeOfTwoCellOfCategory := "twocell" );
    if call.type <> "EXPR_FUNCCALL_1ARGS" or call.funcref.type <> "EXPR_REF_GVAR"
       or not IsBound( roles.(call.funcref.gvar) ) then return fail; fi;
    role := roles.(call.funcref.gvar);
    projection := rec( type := "EXPR_ELM_REC_NAME", name := "category",
        record := rec( type := "EXPR_ELM_LIST", list := rec( type := "EXPR_REF_LVAR", lvar := 1 ),
                       pos := rec( type := "EXPR_INT", value := 1 ) ) );
    # Accept a leading assertion only for a filter known to hold on the receiver category.
    if Length( tree.stats.statements ) = 2 then
        guard := tree.stats.statements[1];
        if guard.type <> "STAT_ASSERT_2ARGS" or guard.condition.type <> "EXPR_FUNCCALL_1ARGS"
           or guard.condition.args <> [ projection ] or guard.condition.funcref.type <> "EXPR_REF_GVAR"
           or not IsBoundGlobal( guard.condition.funcref.gvar ) then return fail; fi;
        guard := ValueGlobal( guard.condition.funcref.gvar );
        if not IsFilter( guard ) then return fail; fi;
        if IsBound( context[index].filters ) then
            if not IsSpecializationOfFilter( guard, context[index].filters[1] ) then return fail; fi;
        elif not IS_SUBSET_FLAGS( FlagsType( TypeObj( context[index].cat ) ), FLAGS_FILTER( guard ) ) then return fail; fi;
    fi;
    arg := call.args[1];
    if foreign then
        # A foreign datum may only occupy the datum slot of a known constructor shape.
        if role = "morphism" then
            if types <> List( [ "category", "object", "morphism_datum", "object" ],
                  r -> CapJitTypeOverCategoryParameter( r, parameter ) ) then return fail; fi;
        elif role = "object" then
            if types <> List( [ "category", "object_datum" ],
                  r -> CapJitTypeOverCategoryParameter( r, parameter ) ) then return fail; fi;
        else return fail;
        fi;
    fi;
    if arg = projection then
        result := CapJitTypeOverCategoryParameter( role, parameter );
    elif not foreign and index < Length( context ) and arg.type = "EXPR_FUNCCALL_1ARGS"
       and arg.funcref.type = "EXPR_REF_GVAR" and arg.funcref.gvar = "UnderlyingCategory"
       and arg.args = [ projection ] then
        result := CapJitTypeOverCategoryParameter( role, context[index+1].parameter );
    else return fail;
    fi;
    while layers > 0 do
        result := CapJitDataTypeOfListOf( result );
        layers := layers - 1;
    od;
    return result;
end );

# Recognize only a single direct return of a CapJit type constructor
# applied to the category field of the first argument. Do not execute it.
BindGlobal( "CAP_JIT_INTERNAL_CATEGORY_PROJECTION", function ( name, types, parameter )
    local sigs, fn, tree, call, roles, projection;
    if IsList( ValueOption( "CapJitSymbolicContext" ) ) then
        return CAP_JIT_INTERNAL_CONTEXT_PROJECTION( name, types, parameter, ValueOption( "CapJitSymbolicContext" ) );
    fi;
    if not IsBound( CAP_JIT_INTERNAL_TYPE_SIGNATURES.(name) ) or
       not ForAll( types, t -> CAP_JIT_INTERNAL_PARAMETER_OF_TYPE( t ) = parameter ) then return fail; fi;
    sigs := Filtered( CAP_JIT_INTERNAL_TYPE_SIGNATURES.(name),
        s -> IsSpecializationOfFilterList( s[1], List( types, t -> t.filter ) ) );
    if Length( sigs ) <> 1 then return fail; fi;
    fn := sigs[1][2];
    if not IsFunction( fn ) or IsOperation( fn ) or IsKernelFunction( fn ) or NumberArgumentsFunction( fn ) <> 1 then return fail; fi;
    tree := SYNTAX_TREE( fn );
    if not IsBound( tree.stats.statements ) or Length( tree.stats.statements ) <> 1
       or tree.stats.statements[1].type <> "STAT_RETURN_OBJ" then return fail; fi;
    call := tree.stats.statements[1].obj;
    roles := rec( CapJitDataTypeOfObjectOfCategory := "object",
                  CapJitDataTypeOfMorphismOfCategory := "morphism",
                  CapJitDataTypeOfTwoCellOfCategory := "twocell" );
    if call.type <> "EXPR_FUNCCALL_1ARGS" or call.funcref.type <> "EXPR_REF_GVAR"
       or not IsBound( roles.(call.funcref.gvar) ) then return fail; fi;
    projection := rec( type := "EXPR_ELM_REC_NAME", name := "category",
        record := rec( type := "EXPR_ELM_LIST", list := rec( type := "EXPR_REF_LVAR", lvar := 1 ),
                       pos := rec( type := "EXPR_INT", value := 1 ) ) );
    if call.args <> [ projection ] or not IsBound( types[1].category_parameter ) then return fail; fi;
    return CapJitTypeOverCategoryParameter( roles.(call.funcref.gvar), parameter );
end );

# A signature may return an input list's element type after checking its
# nesting depth. Interpret only that syntax and verify every assertion.
BindGlobal( "CAP_JIT_INTERNAL_LIST_ELEMENT_PROJECTION", function ( name, types )
    local matches, fn, tree, stats, read, s, t;
    if not IsBound( CAP_JIT_INTERNAL_TYPE_SIGNATURES.(name) )
       or ForAny( CAP_JIT_INTERNAL_TYPE_SIGNATURES.(name), x -> x[1] = "any" ) then return fail; fi;
    matches := Filtered( CAP_JIT_INTERNAL_TYPE_SIGNATURES.(name),
        x -> IsSpecializationOfFilterList( x[1], List( types, y -> y.filter ) ) );
    if Length( matches ) <> 1 then return fail; fi;
    fn := matches[1][2];
    if not IsFunction( fn ) or IsOperation( fn ) or IsKernelFunction( fn )
       or NumberArgumentsFunction( fn ) <> 1 then return fail; fi;
    tree := SYNTAX_TREE( fn );
    if not IsBound( tree.stats.statements ) then return fail; fi;
    stats := tree.stats.statements;
    if IsEmpty( stats ) or Last( stats ).type <> "STAT_RETURN_OBJ" then return fail; fi;
    read := function ( x )
        local item;
        if x.type = "EXPR_ELM_LIST" and x.list = rec( type := "EXPR_REF_LVAR", lvar := 1 )
           and x.pos.type = "EXPR_INT" and x.pos.value in [ 1 .. Length( types ) ] then
            return types[x.pos.value];
        elif x.type = "EXPR_ELM_REC_NAME" and x.name = "element_type" then
            item := read( x.record );
            if item <> fail and item.filter = IsList and IsBound( item.element_type ) then return item.element_type; fi;
        fi;
        return fail;
    end;
    for s in stats{[ 1 .. Length( stats ) - 1 ]} do
        if s.type <> "STAT_ASSERT_2ARGS" or s.condition.type <> "EXPR_EQ"
           or s.condition.right <> rec( type := "EXPR_REF_GVAR", gvar := "IsList" )
           or s.condition.left.type <> "EXPR_ELM_REC_NAME" or s.condition.left.name <> "filter" then return fail; fi;
        t := read( s.condition.left.record );
        if t = fail or t.filter <> IsList then return fail; fi;
    od;
    t := Last( stats ).obj;
    if t.type <> "EXPR_ELM_REC_NAME" or t.name <> "element_type" then return fail; fi;
    return read( t );
end );

# All category-bearing arguments must agree. Never instantiate a category,
# infer equality from a shared filter, or call a category-dependent callback.
InstallGlobalFunction( CAP_JIT_INTERNAL_SYMBOLIC_RESULT, function ( name, types, parameter )
    local info, roles, output, i, required, first, n;
    n := Length( types );
    if n = 1 and IsBoundGlobal( name ) and IsCategory( ValueGlobal( name ) ) then
        return rec( filter := IsBool );
    elif name = "{}" and n = 2 and types[1].filter = IsList
         and types[2] = CapJitTypeOverCategoryParameter( "list_of_integers", parameter ) then
        return types[1];
    elif name = "Concatenation" and n = 1 and types[1].filter = IsList
         and IsBound( types[1].element_type ) and types[1].element_type.filter = IsList then
        return types[1].element_type;
    elif name in [ "CreateCapCategoryObjectWithAttributes", "CreateCapCategoryMorphismWithAttributes" ] then
        # The attributes may store cells of the base. Only the receiver and
        # the endpoints determine the owner of the constructed cell.
        if not IsOddInt( n ) or types[1] <> CapJitTypeOverCategoryParameter( "category", parameter ) then return fail; fi;
        first := 2;
        output := "object";
        if name = "CreateCapCategoryMorphismWithAttributes" then
            if n < 3 or types[2] <> CapJitTypeOverCategoryParameter( "object", parameter )
               or types[3] <> types[2] then return fail; fi;
            first := 4;
            output := "morphism";
        fi;
        for i in [ first, first + 2 .. n - 1 ] do
            if not IsSpecializationOfFilter( IsFunction, types[i].filter ) then return fail; fi;
        od;
        return CapJitTypeOverCategoryParameter( output, parameter );
    fi;
    if name in [ "Source", "Range", "Target" ] then
        roles := [ "morphism" ];
        output := "object";
    elif name = "CapCategory" and Length( types ) = 1 then
        if ForAny( [ "object", "morphism", "twocell" ],
              r -> types[1] = CapJitTypeOverCategoryParameter( r, parameter ) ) then
            return CapJitTypeOverCategoryParameter( "category", parameter );
        fi;
        return fail;
    elif name in [ "Length", "IsEmpty" ] and Length( types ) = 1 and types[1].filter = IsList then
        if name = "Length" then return rec( filter := IsInt ); fi;
        return rec( filter := IsBool );
    elif name = "ListWithIdenticalEntries" and Length( types ) = 2 and types[1].filter = IsInt then
        return CapJitDataTypeOfListOf( types[2] );
    elif name = "[]" and Length( types ) = 2 and types[1].filter = IsList
         and IsBound( types[1].element_type ) and types[2].filter = IsInt then
        return types[1].element_type;
    elif IsBound( CAP_INTERNAL_METHOD_NAME_RECORD.(name) ) then
        info := CAP_INTERNAL_METHOD_NAME_RECORD.(name);
        if IsBound( info.may_return_fail ) or EndsWith( name, "OrFail" ) then return fail; fi;
        roles := info.filter_list;
        if IsEmpty( roles ) or roles[1] <> "category" then return fail; fi;
        if info.install_convenience_without_category and Length( types ) = Length( roles ) - 1 then
            roles := roles{[ 2 .. Length( roles ) ]};
        fi;
        output := info.return_type;
    elif ValueOption( "CapJitSymbolicContext" ) <> fail and not IsBound( types[1].category_parameter )
         and ForAny( types, t -> t.filter = IsList )
         and ForAll( types, t -> CAP_JIT_INTERNAL_PARAMETER_OF_TYPE( t ) in [ fail, parameter ] ) then
        return CAP_JIT_INTERNAL_LIST_ELEMENT_PROJECTION( name, types );
    else
        return CAP_JIT_INTERNAL_CATEGORY_PROJECTION( name, types, parameter );
    fi;
    if Length( roles ) <> n then
        # CAP may declare an additional arity through CapJitAddTypeSignature.
        # Never use this fallback for a conflicting owner or a malformed
        # call at the standard arity.
        if ValueOption( "CapJitSymbolicContext" ) <> fail and n > 0
           and types[1] = CapJitTypeOverCategoryParameter( "category", parameter )
           and ForAll( types, t -> CAP_JIT_INTERNAL_PARAMETER_OF_TYPE( t ) in [ fail, parameter ] )
           and IsBound( CAP_JIT_INTERNAL_TYPE_SIGNATURES.(name) )
           and ForAll( CAP_JIT_INTERNAL_TYPE_SIGNATURES.(name), s -> s[1] <> "any" ) then
            return CAP_JIT_INTERNAL_CATEGORY_PROJECTION( name, types, parameter );
        fi;
        return fail;
    fi;
    for i in [ 1 .. Length( roles ) ] do
        required := CapJitTypeOverCategoryParameter( roles[i], parameter );
        if required = fail or required <> types[i] then return fail; fi;
    od;
    return CapJitTypeOverCategoryParameter( output, parameter );
end );

InstallGlobalFunction( CapJitCategoryParameterWithDataTypes, function ( object_datum, morphism_datum )
    local p, t;
    for t in [ object_datum, morphism_datum ] do
        if t <> fail and ( not IsRecord( t ) or CAP_JIT_INTERNAL_PARAMETER_OF_TYPE( t ) = fail ) then
            Error( "expected a type over a category parameter or fail" );
        fi;
    od;
    p := ShallowCopy( CapJitCategoryParameter( ) );
    p.object_datum := object_datum;
    p.morphism_datum := morphism_datum;
    return Immutable( p );
end );

# Translate only types whose owning category is identified by an exact
# object identity in the previously visited suffix of the tower.
InstallGlobalFunction( CAP_JIT_INTERNAL_ABSTRACT_TYPE, function ( t, context )
    local item, role, element;
    if t = fail then return fail; fi;
    if t.filter = IsList and IsBound( t.element_type ) then
        element := CAP_JIT_INTERNAL_ABSTRACT_TYPE( t.element_type, context );
        if element = fail then return fail; fi;
        return CapJitDataTypeOfListOf( element );
    fi;
    if not IsBound( t.category ) then return fail; fi;
    item := First( context, r -> IsIdenticalObj( r.cat, t.category ) );
    if item = fail then return fail; fi;
    for role in [ "category", "object", "morphism", "twocell" ] do
        if t = CAP_INTERNAL_GET_DATA_TYPE_FROM_STRING( role, item.cat ) then
            return CapJitTypeOverCategoryParameter( role, item.parameter );
        fi;
    od;
    return fail;
end );

InstallGlobalFunction( CapJitAbstractCategoryOperation, function ( cat, name )
    local chain, c, context, p, obj, mor, tree, args, captures, unresolved, visit,
          fn, role, item, entry;
    if not IsBound( cat!.operations.(name) ) or not IsBound( CAP_INTERNAL_METHOD_NAME_RECORD.(name) ) then return fail; fi;
    chain := [];
    c := cat;
    while IsCapCategory( c ) do
        if ForAny( chain, x -> IsIdenticalObj( x, c ) ) then return fail; fi;
        Add( chain, c );
        if not IsBoundGlobal( "HasUnderlyingCategory" ) or not ValueGlobal( "HasUnderlyingCategory" )( c ) then break; fi;
        c := ValueGlobal( "UnderlyingCategory" )( c );
    od;
    context := [];
    for c in Reversed( chain ) do
        obj := CAP_JIT_INTERNAL_ABSTRACT_TYPE( CAP_INTERNAL_GET_DATA_TYPE_FROM_STRING( "object_datum", c ), context );
        mor := CAP_JIT_INTERNAL_ABSTRACT_TYPE( CAP_INTERNAL_GET_DATA_TYPE_FROM_STRING( "morphism_datum", c ), context );
        p := CapJitCategoryParameterWithDataTypes( obj, mor );
        Add( context, rec( cat := c, parameter := p ), 1 );
    od;
    args := List( CAP_INTERNAL_METHOD_NAME_RECORD.(name).filter_list,
        r -> CapJitTypeOverCategoryParameter( r, context[1].parameter ) );
    if fail in args then return fail; fi;
    fn := cat!.operations.(name).func;
    tree := ENHANCED_SYNTAX_TREE( fn : globalize_hvars := true );
    if tree.narg <> Length( args ) or tree.variadic then return fail; fi;
    captures := [];
    unresolved := false;
    visit := function ( node, children, keys, extra )
        local key, val, depth, formal;
        node := ShallowCopy( node );
        for key in keys do node.(key) := children.(key); od;
        if node.type = "EXPR_REF_GVAR" then
            val := ValueGlobal( node.gvar );
            if IsCapCategory( val ) then
                depth := PositionProperty( chain, x -> IsIdenticalObj( x, val ) );
                if depth = fail then unresolved := true; return node; fi;
                formal := Concatenation( "CAP_CAPTURE_", String( depth - 1 ) );
                if not depth in captures then
                    if formal in tree.nams then unresolved := true; return node; fi;
                    Add( captures, depth );
                fi;
                return rec( type := "EXPR_REF_FVAR", func_id := tree.id, name := formal );
            fi;
        fi;
        return node;
    end;
    tree := CapJitIterateOverTree( tree, ReturnFirst, visit, ReturnTrue, true );
    if unresolved then return fail; fi;
    for entry in captures do
        Add( tree.nams, Concatenation( "CAP_CAPTURE_", String( entry - 1 ) ), tree.narg + 1 );
        tree.narg := tree.narg + 1;
        Add( args, CapJitTypeOverCategoryParameter( "category", context[entry].parameter ) );
    od;
    tree.data_type := rec( filter := IsFunction, signature := [ args, fail ] );
    tree := CapJitResolvedGlobalVariables( tree );
    tree := CapJitInlinedArguments( tree );
    tree := CapJitInlinedFunctionCalls( tree );
    tree := CapJitInlinedBindingsFully( tree );
    tree := CapJitInferredDataTypes( tree : CapJitSymbolicContext := context );
    return rec( tree := tree, parameters := List( context, x -> x.parameter ),
        captures := List( captures, i -> i - 1 ) );
end );

# Read direct category constructors as data. Never execute the constructor,
# its installer, or a type signature callback.
InstallGlobalFunction( CapJitConstructorPlan, function ( path, operation )
    local call, select, tree, creates, ctor, assign, receiver, links, input,
          filters, installers, fn, base, methods, visit, requirements, guard,
          name, matches, body, node, key, candidate, flatten, statements, writes, inst, base_assignment;
    call := function ( x )
        if IsRecord( x ) and IsBound( x.funcref ) and IsBound( x.funcref.gvar ) then
            return x.funcref.gvar;
        fi;
        return "";
    end;
    select := function ( root, pred )
        local walk, result;
        result := [];
        walk := function ( x )
            local k;
            if IsRecord( x ) then
                if pred( x ) then Add( result, x ); fi;
                for k in RecNames( x ) do walk( x.(k) ); od;
            elif IsList( x ) and not IsString( x ) then
                for k in [ 1 .. Length( x ) ] do
                    if IsBound( x[k] ) then walk( x[k] ); fi;
                od;
            fi;
        end;
        walk( root );
        return result;
    end;
    tree := SYNTAX_TREE( ReadAsFunction( path ) );
    creates := select( tree, x -> call( x ) = "FunctionWithNamedArguments" and
        Length( select( x, y -> call( y ) = "CreateCapCategory" ) ) = 1 );
    if Length( creates ) <> 1 then return fail; fi;
    ctor := Last( creates[1].args );
    if not IsBound( ctor.stats ) or not IsBound( ctor.stats.statements ) then return fail; fi;
    flatten := function ( x )
        if StartsWith( x.type, "STAT_SEQ" ) then return Concatenation( List( x.statements, flatten ) ); fi;
        return [ x ];
    end;
    # Local positions are meaningful only in their defining lexical scope.
    writes := function ( scope, slot )
        local scan;
        scan := function ( x, depth )
            if IsRecord( x ) then
                if IsBound( x.type ) and x.type = "EXPR_FUNC" then depth := depth + 1; fi;
                if IsBound( x.lvar ) and depth = 0 and x.lvar = slot and x.type <> "EXPR_REF_LVAR" then return 1; fi;
                if IsBound( x.hvar ) and x.hvar = depth * 65536 + slot and x.type <> "EXPR_REF_HVAR" then return 1; fi;
                return Sum( RecNames( x ), k -> scan( x.(k), depth ) );
            elif IsList( x ) and not IsString( x ) then
                return Sum( x, y -> scan( y, depth ) );
            fi;
            return 0;
        end;
        return scan( scope.stats, 0 );
    end;
    statements := flatten( ctor.stats );
    assign := First( statements, x -> x.type = "STAT_ASS_LVAR" and call( x.rhs ) = "CreateCapCategory" );
    if assign = fail or Length( assign.rhs.args ) <> 5 then return fail; fi;
    receiver := rec( type := "EXPR_REF_LVAR", lvar := assign.lvar );
    links := Filtered( statements, x -> call( x ) = "SetUnderlyingCategory" and x.args[1] = receiver );
    if Length( links ) <> 1 then return fail; fi;
    input := links[1].args[2];
    if input.type <> "EXPR_REF_LVAR" or input.lvar > ctor.narg or input.lvar = assign.lvar
       or writes( ctor, input.lvar ) <> 0 or writes( ctor, assign.lvar ) <> 1
       or Position( statements, assign ) >= Position( statements, links[1] ) then return fail; fi;
    filters := assign.rhs.args{[ 2 .. 5 ]};
    if not ForAll( filters, x -> x.type = "EXPR_REF_GVAR" and IsBoundGlobal( x.gvar ) and IsFilter( ValueGlobal( x.gvar ) ) ) then return fail; fi;
    installers := select( tree, x -> call( x ) = "InstallGlobalFunction" and IsBound( x.args[1].gvar )
        and ForAny( statements, y -> call( y ) = x.args[1].gvar and y.args = [ receiver ] )
        and not IsEmpty( select( x, y -> call( y ) = Concatenation( "Add", operation ) ) ) );
    if Length( installers ) <> 1 then return fail; fi;
    inst := Filtered( statements, x -> call( x ) = installers[1].args[1].gvar and x.args = [ receiver ] );
    if Length( inst ) <> 1 or Position( statements, links[1] ) >= Position( statements, inst[1] ) then return fail; fi;
    fn := installers[1].args[2];
    if not IsBound( fn.narg ) or fn.narg <> 1 or fn.variadic then return fail; fi;
    matches := Filtered( flatten( fn.stats ), x -> x.type = "STAT_ASS_LVAR" and call( x.rhs ) = "UnderlyingCategory"
        and x.rhs.args = [ rec( type := "EXPR_REF_LVAR", lvar := 1 ) ] );
    if Length( matches ) <> 1 then return fail; fi;
    base_assignment := matches[1];
    base := base_assignment.lvar;
    if writes( fn, base ) <> 1 or writes( fn, 1 ) <> 0 then return fail; fi;
    statements := flatten( fn.stats );
    guard := function ( x )
        local l, r;
        if x.type = "EXPR_AND" then
            l := guard( x.left ); r := guard( x.right );
            if l <> fail and r <> fail then return Concatenation( l, r ); fi;
        elif call( x ) = "CanCompute" and Length( x.args ) = 2 and x.args[1] = rec( type := "EXPR_REF_LVAR", lvar := base )
             and x.args[2].type = "EXPR_STRING" then return [ x.args[2].value ];
        fi;
        return fail;
    end;
    methods := rec();
    for name in Set( [ operation, "ObjectDatum", "MorphismDatum" ] ) do
        key := Concatenation( "Add", name );
        matches := select( fn, x -> call( x ) = key );
        if Length( matches ) <> 1 then return fail; fi;
        candidate := matches[1];
        if PositionProperty( statements, x -> not IsEmpty( select( x, y -> call( y ) = key ) ) )
           <= Position( statements, base_assignment ) then return fail; fi;
        if Length( candidate.args ) <> 2 or candidate.args[1] <> rec( type := "EXPR_REF_LVAR", lvar := 1 )
           or candidate.args[2].type <> "EXPR_FUNC" then return fail; fi;
        requirements := [];
        body := fn.stats;
        while body <> candidate do
            if StartsWith( body.type, "STAT_SEQ" ) then
                body := First( body.statements, x -> not IsEmpty( select( x, y -> call( y ) = key ) ) );
                if body = fail then return fail; fi;
            elif StartsWith( body.type, "STAT_IF" ) and Length( body.branches ) = 1 then
                node := guard( body.branches[1].condition );
                if node = fail then return fail; fi;
                Append( requirements, node );
                body := body.branches[1].body;
            else return fail;
            fi;
        od;
        body := StructuralCopy( candidate.args[2] );
        if body.narg < 1 or writes( body, 1 ) <> 0 then return fail; fi;
        # Only direct captures of the installer base are supported. Refuse
        # nested external captures rather than guessing a lexical binding.
        visit := function ( x, depth )
            local k;
            if IsRecord( x ) then
                if IsBound( x.type ) and x.type = "EXPR_FUNC" then depth := depth + 1; fi;
                if IsBound( x.hvar ) and QuoInt( x.hvar, 65536 ) >= depth then
                    if depth <> 1 or x.type <> "EXPR_REF_HVAR" or x.hvar <> 65536 + base then return false; fi;
                    Unbind( x.hvar );
                    x.type := "EXPR_FUNCCALL_1ARGS";
                    x.funcref := rec( type := "EXPR_REF_GVAR", gvar := "UnderlyingCategory" );
                    x.args := [ rec( type := "EXPR_REF_LVAR", lvar := 1 ) ];
                fi;
                return ForAll( RecNames( x ), k -> visit( x.(k), depth ) );
            elif IsList( x ) and not IsString( x ) then
                return ForAll( x, y -> visit( y, depth ) );
            fi;
            return true;
        end;
        if not visit( body, 0 ) then return fail; fi;
        methods.(name) := rec( body := body, requirements := requirements );
    od;
    return rec( base_argument := input.lvar, filters := List( filters, x -> ValueGlobal( x.gvar ) ), methods := methods );
end );

InstallGlobalFunction( CapJitCompileConstructorOperation, function ( plan, operation )
    local context, infer, obj, mor, tree, expected, p;
    if plan = fail or not IsBound( plan.methods.(operation) ) then return fail; fi;
    context := [ rec( filters := plan.filters, parameter := CapJitCategoryParameter() ),
                 rec( filters := [ IsCapCategory, IsCapCategoryObject, IsCapCategoryMorphism, IsCapCategoryTwoCell ],
                      parameter := CapJitCategoryParameter() ) ];
    infer := function ( name )
        local args, t;
        if not IsBound( CAP_INTERNAL_METHOD_NAME_RECORD.(name) ) then return fail; fi;
        args := List( CAP_INTERNAL_METHOD_NAME_RECORD.(name).filter_list,
            r -> CapJitTypeOverCategoryParameter( r, context[1].parameter ) );
        if fail in args then return fail; fi;
        t := ENHANCED_SYNTAX_TREE( SYNTAX_TREE_CODE( plan.methods.(name).body ) );
        if t.narg <> Length( args ) or t.variadic then return fail; fi;
        t.data_type := rec( filter := IsFunction, signature := [ args, fail ] );
        t := CapJitResolvedGlobalVariables( t );
        t := CapJitInlinedArguments( t );
        t := CapJitInlinedFunctionCalls( t );
        t := CapJitInlinedBindingsFully( t );
        t := CapJitInferredDataTypes( t : CapJitSymbolicContext := context );
        if not IsBound( t.data_type ) or t.data_type.signature[2] = fail then return fail; fi;
        return t;
    end;
    obj := infer( "ObjectDatum" );
    mor := infer( "MorphismDatum" );
    if obj = fail or mor = fail then return fail; fi;
    obj := obj.data_type.signature[2];
    mor := mor.data_type.signature[2];
    if CAP_JIT_INTERNAL_PARAMETER_OF_TYPE( obj ) <> context[2].parameter
       or CAP_JIT_INTERNAL_PARAMETER_OF_TYPE( mor ) <> context[2].parameter then return fail; fi;
    p := CapJitCategoryParameterWithDataTypes( obj, mor );
    context[1].parameter := p;
    tree := infer( operation );
    if tree = fail then return fail; fi;
    expected := CapJitTypeOverCategoryParameter( CAP_INTERNAL_METHOD_NAME_RECORD.(operation).return_type, p );
    if tree.data_type.signature[2] <> expected then return fail; fi;
    return rec( tree := CapJitResolvedOperations( tree ), parameters := [ p, context[2].parameter ],
        requirements := Union( List( RecNames( plan.methods ), n -> plan.methods.(n).requirements ) ) );
end );
