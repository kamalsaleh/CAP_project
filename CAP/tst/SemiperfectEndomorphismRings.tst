gap> START_TEST( "SemiperfectEndomorphismRings" );
gap> LoadPackage( "CAP", false );;
gap> doctrine := "IsCategoryWithSemiperfectEndomorphismRings";;
gap> Difference( ListOfDefiningOperations( doctrine ), ListOfDefiningOperations( "IsAbCategory" ) );
[ "PrimitiveIdempotentsOfIdentity" ]
gap> C := CreateCapCategory( "Hom-finite" );;
gap> SetIsHomFiniteLinearCategory( C, true );
gap> IsCategoryWithSemiperfectEndomorphismRings( C );
true

# An algorithm for primitive projectors does not require splittings.
gap> D := CreateCapCategory( "one object" );;
gap> SetIsCategoryWithSemiperfectEndomorphismRings( D, true );
gap> AddIsEqualForObjects( D, { cat, a, b } -> true );
gap> AddIsCongruentForMorphisms( D, { cat, f, g } -> IsIdenticalObj( f, g ) );
gap> a := CreateCapCategoryObjectWithAttributes( D );;
gap> p := CreateCapCategoryMorphismWithAttributes( D, a, a );;
gap> q := CreateCapCategoryMorphismWithAttributes( D, a, a );;
gap> AddPrimitiveIdempotentsOfIdentity( D, { cat, x } -> [ p, q ] );
gap> Finalize( D );;
gap> [ IsAbCategory( D ), CanCompute( D, "IdempotentSplitting" ) ];
[ true, false ]
gap> Dop := Opposite( D );;
gap> IsCategoryWithSemiperfectEndomorphismRings( Dop );
true
gap> ListN( PrimitiveIdempotentsOfIdentity( Dop, Opposite( a ) ), [ p, q ], { f, g } -> IsIdenticalObj( Opposite( f ), g ) );
[ true, true ]
gap> T := TerminalCategoryWithMultipleObjects( );;
gap> PrimitiveIdempotentsOfIdentity( "zero" / T );
[ ]
gap> STOP_TEST( "SemiperfectEndomorphismRings", 1 );
