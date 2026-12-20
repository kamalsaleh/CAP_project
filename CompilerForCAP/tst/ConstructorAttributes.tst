gap> START_TEST( "ConstructorAttributes" );
gap> LoadPackage( "CompilerForCAP", false );;
gap> DeclareAttribute( "CapJitExampleDatum", IsCapCategoryObject );;
gap> DeclareOperation( "CapJitExampleObject", [ IsCapCategory, IsInt ] );;
gap> InstallOtherMethodForCompilerForCAP( CapJitExampleObject, [ IsCapCategory, IsInt ],
> function( cat, n )
>     return CreateCapCategoryObjectWithAttributes( cat, CapJitExampleDatum, n );
> end );
gap> CapJitAddTypeSignature( "CapJitExampleObject", [ IsCapCategory, IsInt ], args -> CapJitDataTypeOfObjectOfCategory( args[1].category ) );
gap> c15 := CreateCapCategoryWithDataTypes( "test", IsCapCategory, IsCapCategoryObject,
> IsCapCategoryMorphism, IsCapCategoryTwoCell, rec( filter := IsInt ), fail, fail );;
gap> AddObjectConstructor( c15, function( cat, n ) return CapJitExampleObject( cat, n ); end );
gap> inferred15 := CapJitConstructorAttributes( c15, "ObjectConstructor" );;
gap> List( inferred15, r -> [ r.key, r.depth, r.output.filter = IsInt ] );
[ [ "CapJitExampleDatum", 1, true ] ]
gap> lookup15 := CapJitConstructorAttributeLookup( inferred15 );;
gap> input15 := [ CapJitDataTypeOfObjectOfCategory( c15 ) ];;
gap> lookup15( "CapJitExampleDatum", input15 ).filter = IsInt;
true
gap> lookup15( "CapJitExampleDatum", [ CapJitDataTypeOfMorphismOfCategory( c15 ) ] ) = fail;
true
gap> CapJitConstructorAttributeLookup( Concatenation( inferred15, inferred15 ) )( "CapJitExampleDatum", input15 ) = fail;
true
gap> CAP_JIT_INTERNAL_GET_OUTPUT_TYPE_OF_GLOBAL_FUNCTION_BY_INPUT_TYPES( "CapJitExampleDatum", input15 : CapJitMissingType := lookup15 ).filter = IsInt;
true
gap> IsBound( CAP_JIT_INTERNAL_TYPE_SIGNATURES.CapJitExampleDatum );
false
gap> AddMorphismDatum( c15, function( cat, m ) return CapJitExampleDatum( Source( m ) ); end );
gap> DeclareAttribute( "CapJitExampleMapDatum", IsCapCategoryMorphism );;
gap> AddMorphismConstructor( c15, function( cat, s, n, t )
> return CreateCapCategoryMorphismWithAttributes( cat, s, t, CapJitExampleMapDatum, n ); end );
gap> fp15 := CapJitInferConstructorTypes( [ c15 ], [] );;
gap> fp15.steps;
[ [ 0, 1 ], [ 1, 0 ], [ 0, 1 ], [ 0, 0 ] ]
gap> fp15.datum( c15, "MorphismDatum" ).filter = IsInt;
true
gap> MorphismDatumType( c15 ) = fail;
true
gap> STOP_TEST( "ConstructorAttributes" );
