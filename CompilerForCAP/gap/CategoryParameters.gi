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

# Recognize only a single direct return of a CapJit type constructor
# applied to the category field of the first argument. Do not execute it.
BindGlobal( "CAP_JIT_INTERNAL_CATEGORY_PROJECTION", function ( name, types, parameter )
    local sigs, fn, tree, call, roles, projection;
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
