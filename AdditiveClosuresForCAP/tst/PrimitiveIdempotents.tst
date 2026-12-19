gap> START_TEST( "PrimitiveIdempotents" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> check := function( k )
>     local C, x, e, f, verify, ids;
>     C := CategoryOfRows( k );
>     Assert( 0, IsCategoryWithSemiperfectEndomorphismRings( C ) );
>     Assert( 0, List( [ 0, 1, 2 ], n -> IsLocalEndomorphismRing( n / C ) ) = [ false, true, false ] );
>     Assert( 0, IsEmpty( PrimitiveIdempotentsOfIdentity( 0 / C ) ) );
>     x := 3 / C;
>     e := MorphismConstructor( C, x, HomalgMatrix( [ [ 1, 0, 1 ], [ 0, 1, 1 ], [ 0, 0, 0 ] ], 3, 3, k ), x );
>     f := MorphismConstructor( C, x, HomalgMatrix( [ [ 0, 1, 0 ], [ 0, 0, 0 ], [ 0, 0, 0 ] ], 3, 3, k ), x );
>     verify := function( D, a, l, n )
>         local i, j;
>         Assert( 0, Length( l ) = n );
>         Assert( 0, IsCongruentForMorphisms( D, Sum( l ), a ) );
>         for i in [ 1 .. n ] do
>             Assert( 0, IsPrimitiveIdempotentMorphism( D, l[i] ) );
>             for j in [ 1 .. n ] do
>                 Assert( 0, i = j or IsZeroForMorphisms( D, PreCompose( D, l[i], l[j] ) ) );
>             od;
>         od;
>     end;
>     ids := PrimitiveIdempotentsOfIdentity( C, x );
>     verify( C, IdentityMorphism( x ), ids, 3 );
>     verify( C, e, PrimitiveIdempotentDecomposition( e ), 2 );
>     verify( Opposite( C ), Opposite( e ), PrimitiveIdempotentDecomposition( Opposite( e ) ), 2 );
>     Assert( 0, not IsPrimitiveIdempotentMorphism( e ) and not IsPrimitiveIdempotentMorphism( f ) );
>     Assert( 0, IsEmpty( PrimitiveIdempotentDecomposition( ZeroMorphism( x, x ) ) ) );
> end;;
gap> check( HomalgFieldOfRationals( ) );
gap> check( HomalgRingOfIntegers( 2 ) );
gap> CanCompute( CategoryOfRows( HomalgRingOfIntegers( ) ), "PrimitiveIdempotentsOfIdentity" );
false
gap> STOP_TEST( "PrimitiveIdempotents", 1 );
