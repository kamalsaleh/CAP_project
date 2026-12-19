gap> START_TEST( "KrullSchmidtMaps" );
gap> LoadPackage( "CAP", false );;

# Install only the paired operation. Distinguish the two components by
# their endpoints to test order and variance in the opposite category.
gap> C := CreateCapCategory( "chosen decomposition" );;
gap> SetIsKrullSchmidtCategory( C, true );
gap> AddIsEqualForObjects( C, { cat, a, b } -> IsIdenticalObj( a, b ) );
gap> AddIsCongruentForMorphisms( C, { cat, f, g } -> IsIdenticalObj( f, g ) );
gap> x := CreateCapCategoryObjectWithAttributes( C );;
gap> l := List( [ 1, 2 ], j -> CreateCapCategoryObjectWithAttributes( C ) );;
gap> i := List( l, a -> CreateCapCategoryMorphismWithAttributes( C, a, x ) );;
gap> p := List( l, a -> CreateCapCategoryMorphismWithAttributes( C, x, a ) );;
gap> AddKrullSchmidtDecompositionOfObject( C, { cat, a } -> [ i, p ] );
gap> Finalize( C );;
gap> D := Opposite( C : only_primitive_operations := true );;
gap> y := Opposite( x );;
gap> s := KrullSchmidtDecompositionOfObject( D, y );;
gap> same := { a, b } -> ListN( a, b, { f, g } -> IsIdenticalObj( Opposite( f ), g ) );;
gap> [ same( s[1], p ), same( s[2], i ) ];
[ [ true, true ], [ true, true ] ]
gap> same( EmbeddingsOfIndecomposableSummands( D, y ), p );
[ true, true ]
gap> same( ProjectionsOntoIndecomposableSummands( D, y ), i );
[ true, true ]
gap> same( IndecomposableSummandsOfObject( D, y ), l );
[ true, true ]
gap> IsIndecomposableObject( D, y );
false
gap> STOP_TEST( "KrullSchmidtMaps", 1 );
