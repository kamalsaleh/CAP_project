gap> LoadPackage( "LinearClosuresForCAP", false );;
gap> START_TEST( "SupportMorphisms.tst" );
gap> k := HomalgFieldOfRationals( );;
gap> C := CategoryOfRows( k );;
gap> a := 1 / C;; b := 2 / C;;
gap> L := LinearClosure( k, C );;
gap> u := LinearClosureObject( L, a );; v := LinearClosureObject( L, b );;
gap> lift := f -> MorphismConstructor( L, u, Pair( [ One( k ) ], [ f ] ), v );;
gap> List( [ IdentityMorphism( a ), IdentityMorphism( b ), ZeroMorphism( C, a, b ) ], f -> IsWellDefined( lift( f ) ) );
[ false, false, true ]
gap> IsWellDefined( ZeroMorphism( L, u, v ) );
true
gap> bad := MorphismConstructor( C, a, HomalgIdentityMatrix( 1, k ), b );;
gap> IsWellDefined( lift( bad ) );
false
gap> other := CategoryOfRows( HomalgRingOfIntegers( 2 ) );;
gap> foreign := CreateCapCategoryMorphismWithAttributes( L, u, v, CoefficientsList, [ One( k ) ],
>     SupportMorphisms, [ ZeroMorphism( other, 1 / other, 2 / other ) ] );;
gap> IsWellDefined( foreign );
false
gap> STOP_TEST( "SupportMorphisms.tst", 1 );
