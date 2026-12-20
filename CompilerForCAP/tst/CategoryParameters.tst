gap> START_TEST( "CategoryParameters" );
gap> LoadPackage( "CompilerForCAP", false );;
gap> role17 := CapJitTypeOverCategoryParameter;;
gap> a17 := CapJitCategoryParameter();;
gap> other17 := CapJitCategoryParameter();;
gap> b17 := CapJitCategoryParameterWithDataTypes(
> role17( "list_of_objects", a17 ), role17( "list_of_lists_of_morphisms", a17 ) );;
gap> f17 := CapJitCategoryParameterWithDataTypes(
> role17( "morphism", b17 ), role17( "morphism", b17 ) );;
gap> infer17 := CAP_JIT_INTERNAL_GET_OUTPUT_TYPE_OF_GLOBAL_FUNCTION_BY_INPUT_TYPES;;
gap> m17 := role17( "morphism", a17 );;
gap> infer17( "PreCompose", [ m17, role17( "morphism", other17 ) ] ) = fail;
true
gap> infer17( "PreCompose", [ role17( "category", other17 ), m17, m17 ] ) = fail;
true
gap> infer17( "PreCompose", [ m17, rec( filter := IsCapCategoryMorphism, category := false ) ] ) = fail;
true
gap> infer17( "PreCompose", [ m17, m17 ] ) = m17;
true
gap> infer17( "DirectSum", [ role17( "list_of_objects", a17 ) ] ) = role17( "object", a17 );
true
gap> infer17( "Source", [ m17 ] ) = role17( "object", a17 );
true
gap> infer17( "ObjectDatum", [ role17( "object", a17 ) ] ) = fail;
true
gap> infer17( "ObjectDatum", [ role17( "category", f17 ), role17( "object", f17 ) ] ) = role17( "morphism", b17 );
true
gap> mat17 := infer17( "MorphismDatum", [ role17( "category", b17 ), role17( "morphism", b17 ) ] );;
gap> idx17 := rec( filter := IsInt );;
gap> infer17( "[]", [ infer17( "[]", [ mat17, idx17 ] ), idx17 ] ) = m17;
true
gap> compose17 := function( cat, inner, x, y )
> return MorphismConstructor( cat, Source( x ),
>     PreCompose( inner, MorphismDatum( cat, x ), MorphismDatum( cat, y ) ), Range( y ) );
> end;;
gap> tree17 := ENHANCED_SYNTAX_TREE( compose17 );;
gap> tree17.data_type := rec( filter := IsFunction, signature := [
> [ role17( "category", f17 ), role17( "category", b17 ),
> role17( "morphism", f17 ), role17( "morphism", f17 ) ], fail ] );;
gap> typed17 := CapJitInferredDataTypes( tree17 );;
gap> typed17.data_type.signature[2] = role17( "morphism", f17 );
true
gap> CapJitResolvedOperations( typed17 ).data_type.signature[2] = role17( "morphism", f17 );
true
gap> DeclareOperation( "CapJitExamplePair", [ IsCapCategory, IsCapCategoryObject, IsCapCategoryObject ] );;
gap> CapJitAddTypeSignature( "CapJitExamplePair", [ IsCapCategory, IsCapCategoryObject, IsCapCategoryObject ],
> function( inputs ) return CapJitDataTypeOfObjectOfCategory( inputs[1].category ); end );
gap> o17 := role17( "object", a17 );;
gap> infer17( "CapJitExamplePair", [ role17( "category", a17 ), o17, o17 ] ) = o17;
true
gap> infer17( "CapJitExamplePair", [ role17( "category", a17 ), o17, role17( "object", other17 ) ] ) = fail;
true
gap> infer17( "MorphismConstructor", [ role17( "category", f17 ), role17( "object", f17 ), m17, role17( "object", f17 ) ] ) = fail;
true
gap> receiver18 := CreateCapCategory( "receiver" );;
gap> make18 := c -> function( cat, f, g ) return PreCompose( c, f, g ); end;;
gap> AddPreCompose( receiver18, make18( receiver18 ) );;
gap> abstract18 := CapJitAbstractCategoryOperation( receiver18, "PreCompose" );;
gap> abstract18.captures;
[ 0 ]
gap> abstract18.tree.data_type.signature[2] = role17( "morphism", abstract18.parameters[1] );
true
gap> outside18 := CreateCapCategory( "outside" );;
gap> AddPreCompose( outside18, make18( receiver18 ) );;
gap> CapJitAbstractCategoryOperation( outside18, "PreCompose" ) = fail;
true
gap> # Resolve a nested signature with only declaration filters, without a category instance.
gap> DeclareOperation( "CapJitExampleTable", [ IsCapCategoryObject ] );;
gap> CapJitAddTypeSignature( "CapJitExampleTable", [ IsCapCategoryObject ],
> function( inputs )
>     Assert( 0, IsCapCategory( inputs[1].category ) );
>     return CapJitDataTypeOfListOf( CapJitDataTypeOfListOf(
>         CapJitDataTypeOfMorphismOfCategory( inputs[1].category ) ) );
> end );
gap> ctx19 := [ rec( parameter := a17, filters := [ IsCapCategory, IsCapCategoryObject, IsCapCategoryMorphism, IsCapCategoryTwoCell ] ) ];;
gap> infer17( "CapJitExampleTable", [ o17 ] : CapJitSymbolicContext := ctx19 ) = role17( "list_of_lists_of_morphisms", a17 );
true
gap> infer17( "CapJitExampleTable", [ m17 ] : CapJitSymbolicContext := ctx19 ) = fail;
true
gap> infer17( "CapJitExampleTable", [ role17( "object", other17 ) ] : CapJitSymbolicContext := ctx19 ) = fail;
true
gap> # Resolve generic list projections only when all declared guards hold.
gap> DeclareGlobalFunction( "CapJitExampleFlatten" );
gap> CapJitAddTypeSignature( "CapJitExampleFlatten", [ IsInt, IsList ],
> function( inputs )
>     Assert( 0, inputs[2].element_type.filter = IsList );
>     return inputs[2].element_type;
> end );
gap> row110 := role17( "list_of_morphisms", a17 );;
gap> infer17( "CapJitExampleFlatten", [ idx17, mat17 ] : CapJitSymbolicContext := ctx19 ) = row110;
true
gap> infer17( "CapJitExampleFlatten", [ idx17, row110 ] : CapJitSymbolicContext := ctx19 ) = fail;
true
gap> infer17( "Concatenation", [ mat17 ] ) = row110;
true
gap> infer17( "{}", [ row110, role17( "list_of_integers", a17 ) ] ) = row110;
true
gap> infer17( "{}", [ row110, row110 ] ) = fail;
true
gap> cat110 := role17( "category", a17 );;
gap> infer17( "DirectSumFunctorial", [ cat110, row110 ] : CapJitSymbolicContext := ctx19 ) = m17;
true
gap> infer17( "DirectSumFunctorial", [ cat110, role17( "list_of_morphisms", other17 ) ] : CapJitSymbolicContext := ctx19 ) = fail;
true
gap> infer17( "CreateCapCategoryMorphismWithAttributes", [ cat110, o17, o17 ] ) = m17;
true
gap> infer17( "CreateCapCategoryMorphismWithAttributes", [ cat110, o17, role17( "object", other17 ) ] ) = fail;
true
gap> STOP_TEST( "CategoryParameters" );
