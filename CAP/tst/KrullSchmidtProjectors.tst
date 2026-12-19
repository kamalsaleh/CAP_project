gap> START_TEST( "KrullSchmidtProjectors" );
gap> LoadPackage( "CAP", false );;

# The only decomposition algorithm supplied is the paired one.
# Use distinct maps even for repeated copies of the same summand.
gap> C := CreateCapCategory( "two copies" );;
gap> SetIsKrullSchmidtCategory( C, true );
gap> AddIsEqualForObjects( C, { cat, a, b } -> IsIdenticalObj( a, b ) );
gap> AddIsCongruentForMorphisms( C, { cat, f, g } -> IsIdenticalObj( f, g ) );
gap> x := CreateCapCategoryObjectWithAttributes( C );;
gap> y := CreateCapCategoryObjectWithAttributes( C );;
gap> i := List( [ 1, 2 ], j -> CreateCapCategoryMorphismWithAttributes( C, y, x ) );;
gap> p := List( [ 1, 2 ], j -> CreateCapCategoryMorphismWithAttributes( C, x, y ) );;
gap> es := List( [ 1, 2 ], j -> CreateCapCategoryMorphismWithAttributes( C, x, x ) );;
gap> AddPreCompose( C, function( cat, f, g )
>     local j;
>     j := PositionProperty( p, h -> IsIdenticalObj( h, f ) );
>     Assert( 0, j <> fail and IsIdenticalObj( g, i[j] ) );
>     return es[j];
> end );
gap> AddKrullSchmidtDecompositionOfObject( C, { cat, a } -> [ i, p ] );
gap> Finalize( C );;
gap> ListN( PrimitiveIdempotentsOfIdentity( C, x ), es, IsIdenticalObj );
[ true, true ]
gap> IsLocalEndomorphismRing( C, x );
false
gap> STOP_TEST( "KrullSchmidtProjectors", 1 );
