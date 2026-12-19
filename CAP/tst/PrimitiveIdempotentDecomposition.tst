gap> START_TEST( "PrimitiveIdempotentDecomposition" );
gap> LoadPackage( "CAP", false );;
gap> T := TerminalCategoryWithMultipleObjects( );;
gap> PrimitiveIdempotentDecomposition( T, IdentityMorphism( "zero" / T ) );
[ ]

# An implementation in the endomorphism ring suffices without splittings.
gap> C := CreateCapCategory( "local" );;
gap> SetIsCategoryWithSemiperfectEndomorphismRings( C, true );
gap> AddIsEqualForObjects( C, { cat, a, b } -> true );
gap> AddIsCongruentForMorphisms( C, { cat, f, g } -> IsIdenticalObj( f, g ) );
gap> x := CreateCapCategoryObjectWithAttributes( C );;
gap> p := CreateCapCategoryMorphismWithAttributes( C, x, x );;
gap> AddIdentityMorphism( C, { cat, a } -> p );
gap> AddIsIdempotent( C, { cat, e } -> true );
gap> AddPrimitiveIdempotentDecomposition( C, { cat, e } -> [ e ] );
gap> Finalize( C );;
gap> [ CanCompute( C, "IdempotentSplitting" ), IsPrimitiveIdempotentMorphism( p ), IsLocalEndomorphismRing( x ) ];
[ false, true, true ]
gap> STOP_TEST( "PrimitiveIdempotentDecomposition", 1 );
