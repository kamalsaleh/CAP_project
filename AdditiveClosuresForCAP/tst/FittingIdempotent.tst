# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "FittingIdempotent" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> check := function( k )
>     local C, x, f, e, y, z;
>     C := CategoryOfRows( k );
>     x := 3 / C;
>     f := MorphismConstructor( C, x, HomalgMatrix( [ [ 3, 1, 0 ], [ 0, 0, 1 ], [ 0, 0, 0 ] ], 3, 3, k ), x );
>     e := FittingIdempotent( C, f );
>     Assert( 0, IsIdempotent( e ) and PreCompose( e, f ) = PreCompose( f, e ) );
>     Assert( 0, 9 * e = PreCompose( f, f ) and RankOfObject( ImageObjectOfIdempotent( e ) ) = 1 );
>     Assert( 0, FittingIdempotent( e ) = e and FittingIdempotent( Opposite( f ) ) = Opposite( e ) );
>     Assert( 0, FittingIdempotent( IdentityMorphism( x ) ) = IdentityMorphism( x ) );
>     y := 0 / C;
>     Assert( 0, FittingIdempotent( IdentityMorphism( y ) ) = IdentityMorphism( y ) );
>     z := MorphismConstructor( C, x, HomalgMatrix( [ [ 0, 1, 0 ], [ 0, 0, 1 ], [ 0, 0, 0 ] ], 3, 3, k ), x );
>     Assert( 0, IsZeroForMorphisms( FittingIdempotent( z ) ) );
> end;;
gap> check( HomalgFieldOfRationals( ) );
gap> check( HomalgRingOfIntegers( 2 ) );
gap> STOP_TEST( "FittingIdempotent", 1 );
