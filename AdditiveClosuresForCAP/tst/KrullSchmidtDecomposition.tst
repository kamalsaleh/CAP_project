gap> START_TEST( "KrullSchmidtDecomposition" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> check := function( k )
>     local C, x, d, i, j, e, y, projectors;
>     C := CategoryOfRows( k );
>     Assert( 0, IsKrullSchmidtCategory( C ) );
>     Assert( 0, KrullSchmidtDecompositionOfObject( C, 0 / C ) = [ [ ], [ ] ] );
>     x := 3 / C;
>     d := KrullSchmidtDecompositionOfObject( x );
>     Assert( 0, KrullSchmidtDecompositionOfObjectOrFail( C, x ) = d );
>     Assert( 0, KrullSchmidtDecompositionOfObjectOrFail( 0 / C ) = [ [ ], [ ] ] );
>     Assert( 0, List( [ 0, 1, 3 ], n -> IsIndecomposableObject( n / C ) ) = [ false, true, false ] );
>     Assert( 0, List( IndecomposableSummandsOfObject( x ), RankOfObject ) = [ 1, 1, 1 ] );
>     Assert( 0, EmbeddingsOfIndecomposableSummands( x ) = d[1] );
>     Assert( 0, ProjectionsOntoIndecomposableSummands( x ) = d[2] );
>     Assert( 0, List( d, Length ) = [ 3, 3 ] );
>     projectors := PrimitiveIdempotentsOfIdentity( C, x );
>     for i in [ 1 .. 3 ] do
>         y := Source( d[1][i] );
>         Assert( 0, RankOfObject( y ) = 1 and IsLocalEndomorphismRing( y ) );
>         Assert( 0, IsCongruentForMorphisms( C, PreCompose( C, d[2][i], d[1][i] ), projectors[i] ) );
>         for j in [ 1 .. 3 ] do
>             e := PreCompose( C, d[1][i], d[2][j] );
>             if i = j then
>                 Assert( 0, IsCongruentForMorphisms( C, e, IdentityMorphism( y ) ) );
>             else
>                 Assert( 0, IsZeroForMorphisms( C, e ) );
>             fi;
>         od;
>     od;
>     Assert( 0, IsCongruentForMorphisms( C, Sum( projectors ), IdentityMorphism( x ) ) );
> end;;
gap> check( HomalgFieldOfRationals( ) );
gap> check( HomalgRingOfIntegers( 2 ) );
gap> STOP_TEST( "KrullSchmidtDecomposition", 1 );
