# SPDX-License-Identifier: GPL-2.0-or-later
# Inspect normalized return expressions without compiling or executing the method.
BindGlobal( "CAP_JIT_INTERNAL_CONSTRUCTOR_RETURN", function ( func, cat, inputs )
    local tree;
    tree := ENHANCED_SYNTAX_TREE( func : globalize_hvars := true, given_arguments := [ cat ] );
    tree.data_type := rec( filter := IsFunction, signature := [ inputs, fail ] );
    tree := CapJitResolvedGlobalVariables( tree );
    tree := CapJitInlinedArguments( tree );
    tree := CapJitInlinedFunctionCalls( tree );
    tree := CapJitInlinedBindingsFully( tree );
    tree := CapJitInferredDataTypes( tree );
    if ValueOption( "CapJitReturnSignature" ) = true then
        if not IsBound( tree.data_type ) then return fail; fi;
        return tree.data_type.signature[2];
    fi;
    return tree.bindings.BINDING_RETURN_VALUE;
end );

BindGlobal( "CAP_JIT_INTERNAL_CONSTRUCTOR_ATTRIBUTES", function ( cat, op )
    local expected, first, inputs, receiver, func, seen, tree, args, name, methods, filters, rows, i, attr;
    if op = "ObjectConstructor" then
        expected := "CreateCapCategoryObjectWithAttributes";
        first := 2;
        receiver := CapJitDataTypeOfObjectOfCategory( cat );
    elif op = "MorphismConstructor" then
        expected := "CreateCapCategoryMorphismWithAttributes";
        first := 4;
        receiver := CapJitDataTypeOfMorphismOfCategory( cat );
    else
        return [];
    fi;
    if not IsBound( cat!.operations.(op) ) then return []; fi;
    inputs := CAP_INTERNAL_GET_DATA_TYPES_FROM_STRINGS( CAP_INTERNAL_METHOD_NAME_RECORD.(op).filter_list, cat );
    if fail in inputs then return []; fi;
    func := cat!.operations.(op).func;
    seen := [];
    while not ForAny( seen, f -> IsIdenticalObj( f, func ) ) do
        Add( seen, func );
        Add( CAP_JIT_INTERNAL_COMPILED_FUNCTIONS_STACK, func );
        tree := CAP_JIT_INTERNAL_CONSTRUCTOR_RETURN( func, cat, inputs : CapJitBlindAttributes := true );
        Remove( CAP_JIT_INTERNAL_COMPILED_FUNCTIONS_STACK );
        if not IsBound( tree.funcref ) or not IsBound( tree.funcref.gvar ) then return []; fi;
        args := AsListMut( tree.args );
        if IsEmpty( args ) or not IsBound( args[1].gvar ) or not IsIdenticalObj( ValueGlobal( args[1].gvar ), cat ) then return []; fi;
        name := NameFunction( ValueGlobal( tree.funcref.gvar ) );
        if name = expected then
            rows := [];
            for i in [ first, first + 2 .. Length( args ) - 1 ] do
                if not IsBound( args[i].gvar ) or not IsBound( args[i+1].data_type ) then continue; fi;
                attr := ValueGlobal( args[i].gvar );
                if IsAttribute( attr ) then
                    Add( rows, rec( ctor := op, key := NameFunction( attr ), input := receiver,
                         output := args[i+1].data_type, depth := Length( seen ) - 1 ) );
                fi;
            od;
            return rows;
        fi;
        if not IsBound( CAP_JIT_INTERNAL_KNOWN_METHODS.(name) ) or not ForAll( args, a -> IsBound( a.data_type ) ) then return []; fi;
        inputs := List( args, a -> a.data_type );
        filters := List( inputs, t -> t.filter );
        methods := Filtered( CAP_JIT_INTERNAL_KNOWN_METHODS.(name),
            m -> Length( m.filters ) = Length( args ) and IsSpecializationOfFilterList( m.filters, filters ) );
        if Length( methods ) <> 1 then return []; fi;
        func := methods[1].method;
    od;
    return [];
end );

# A local lookup function. Never add an instance-specific signature to the global table.
InstallGlobalFunction( "CapJitConstructorAttributeLookup", function ( rows )
    return function ( name, args )
        local matches;
        if Length( args ) <> 1 or not IsBound( args[1].category ) then return fail; fi;
        matches := Filtered( rows, row -> row.key = name and row.input.filter = args[1].filter
            and IsIdenticalObj( row.input.category, args[1].category ) );
        if Length( matches ) <> 1 then return fail; fi;
        return matches[1].output;
    end;
end );

# Restore compiler state when the caller uses GAP's non-interactive error handling.
InstallGlobalFunction( "CapJitConstructorAttributes", function ( cat, op )
    local stack, depth, options, result;
    stack := CAP_JIT_INTERNAL_COMPILED_FUNCTIONS_STACK;
    depth := Length( stack );
    options := ShallowCopy( OptionsStack );
    result := CALL_WITH_CATCH( CAP_JIT_INTERNAL_CONSTRUCTOR_ATTRIBUTES, [ cat, op ] );
    if not result[1] then
        while Length( stack ) > depth do Remove( stack ); od;
        while not IsEmpty( OptionsStack ) do Remove( OptionsStack ); od;
        Append( OptionsStack, options );
        return fail;
    fi;
    return result[2];
end );

BindGlobal( "CAP_JIT_INTERNAL_DATUM_BODY", function ( cat, name )
    local func, inputs, tree;
    func := cat!.operations.(name).func;
    inputs := CAP_INTERNAL_GET_DATA_TYPES_FROM_STRINGS( CAP_INTERNAL_METHOD_NAME_RECORD.(name).filter_list, cat );
    if fail in inputs then return fail; fi;
    Add( CAP_JIT_INTERNAL_COMPILED_FUNCTIONS_STACK, func );
    tree := CAP_JIT_INTERNAL_CONSTRUCTOR_RETURN( func, cat, inputs : CapJitReturnSignature := true );
    Remove( CAP_JIT_INTERNAL_COMPILED_FUNCTIONS_STACK );
    return tree;
end );

InstallGlobalFunction( "CapJitInferConstructorTypes", function ( categories, seeds )
    local entries, rows, datum, lookup, pending, more, steps, e, name, op, r, stack, depth, options, item;
    entries := List( categories, c -> rec( cat := c, types := rec(), inspected := [] ) );
    rows := ShallowCopy( seeds );
    steps := [];
    datum := function ( cat, key )
        local entry;
        entry := First( entries, x -> IsIdenticalObj( x.cat, cat ) );
        if entry = fail or not IsBound( entry.types.(key) ) then return fail; fi;
        return entry.types.(key);
    end;
    lookup := CapJitConstructorAttributeLookup( rows );
    stack := CAP_JIT_INTERNAL_COMPILED_FUNCTIONS_STACK;
    repeat
        pending := [];
        more := [];
        for e in entries do
            for name in [ "ObjectDatum", "MorphismDatum" ] do
                if ValueGlobal( Concatenation( name, "Type" ) )( e.cat ) = fail
                   and not IsBound( e.types.(name) ) and IsBound( e.cat!.operations.(name) ) then
                    depth := Length( stack );
                    options := ShallowCopy( OptionsStack );
                    r := CALL_WITH_CATCH( CAP_JIT_INTERNAL_DATUM_BODY, [ e.cat, name ]
                        : CAPDatumFallback := datum, CapJitMissingType := lookup, CapJitProbing := true );
                    if not r[1] then
                        while Length( stack ) > depth do Remove( stack ); od;
                        while not IsEmpty( OptionsStack ) do Remove( OptionsStack ); od;
                        Append( OptionsStack, options );
                    elif r[2] <> fail then
                        Add( pending, [ e, name, r[2] ] );
                    fi;
                fi;
            od;
            for op in [ "ObjectConstructor", "MorphismConstructor" ] do
                if op in e.inspected or not IsBound( e.cat!.operations.(op) ) then continue; fi;
                r := CapJitConstructorAttributes( e.cat, op : CAPDatumFallback := datum );
                if r <> fail and not IsEmpty( r ) then
                    Add( e.inspected, op );
                    Append( more, r );
                fi;
            od;
        od;
        for item in pending do item[1].types.(item[2]) := item[3]; od;
        Append( rows, more );
        Add( steps, [ Length( pending ), Length( more ) ] );
    until IsEmpty( pending ) and IsEmpty( more );
    return rec( datum := datum, lookup := lookup, rows := rows, steps := steps );
end );
