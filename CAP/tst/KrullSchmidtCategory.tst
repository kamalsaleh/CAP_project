gap> START_TEST( "KrullSchmidtCategory" );
gap> LoadPackage( "CAP", false );;
gap> C := CreateCapCategory( "Krull-Schmidt" );;
gap> SetIsKrullSchmidtCategory( C, true );
gap> [ IsAdditiveCategory( C ), IsIdempotentCompleteCategory( C ), IsCategoryWithSemiperfectEndomorphismRings( C ) ];
[ true, true, true ]
gap> ops := ListOfDefiningOperations( "IsKrullSchmidtCategory" );;
gap> IsSubset( ops, [ "DirectSum", "PrimitiveIdempotentsOfIdentity", "IdempotentSplitting" ] );
true

# Hom-finiteness and additivity alone do not guarantee splitting.
gap> D := CreateCapCategory( "additive" );;
gap> SetIsAdditiveCategory( D, true );
gap> SetIsHomFiniteLinearCategory( D, true );
gap> HasIsKrullSchmidtCategory( D );
false
gap> SetIsIdempotentCompleteCategory( D, true );
gap> IsKrullSchmidtCategory( D );
true
gap> AddIsCongruentForMorphisms( D, { cat, f, g } -> IsIdenticalObj( f, g ) );
gap> Finalize( D );;
gap> IsKrullSchmidtCategory( Opposite( D ) );
true
gap> STOP_TEST( "KrullSchmidtCategory", 1 );
