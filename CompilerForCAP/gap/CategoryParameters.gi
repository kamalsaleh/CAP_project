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
    elif role in [ "bool", "integer", "list_of_integers" ] then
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
    local index, filters, t, role, sigs, fn, tree, call, arg, roles, projection, target, foreign, guard;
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
            Add( filters, CAP_INTERNAL_GET_DATA_TYPE_FROM_STRING( role, target.cat ).filter );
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
        if not IsFilter( guard ) or not IS_SUBSET_FLAGS( FlagsType( TypeObj( context[index].cat ) ), FLAGS_FILTER( guard ) ) then return fail; fi;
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
    if arg = projection then return CapJitTypeOverCategoryParameter( role, parameter ); fi;
    if not foreign and index < Length( context ) and arg.type = "EXPR_FUNCCALL_1ARGS"
       and arg.funcref.type = "EXPR_REF_GVAR" and arg.funcref.gvar = "UnderlyingCategory"
       and arg.args = [ projection ] then
        return CapJitTypeOverCategoryParameter( role, context[index+1].parameter );
    fi;
    return fail;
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

# All category-bearing arguments must agree. Never instantiate a category,
# infer equality from a shared filter, or call a category-dependent callback.
InstallGlobalFunction( CAP_JIT_INTERNAL_SYMBOLIC_RESULT, function ( name, types, parameter )
    local info, roles, output, i, required;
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
    else
        return CAP_JIT_INTERNAL_CATEGORY_PROJECTION( name, types, parameter );
    fi;
    if Length( roles ) <> Length( types ) then return fail; fi;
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
