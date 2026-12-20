# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> START_TEST( "YonedaProduct" );
gap> checkProducts := function( k )
>     local C, x, y, f, g, a, b, p, q, seq, n;
>     C := CategoryOfRows( k );
>     x := 1 / C;
>     y := 2 / C;
>     f := BasisOfExternalHom( x, y )[1];
>     g := BasisOfExternalHom( y, x )[2];
>     a := CoefficientsOfExtension( C, x, y, 0, [ f ] );
>     b := CoefficientsOfExtension( C, y, x, 0, [ g ] );
>     p := YonedaProduct( C, [ y, x, y ], 0, 0, b, a );
>     Assert( 0, ExtensionFromCoefficients( C, y, y, 0, p ) = [ PreCompose( g, f ) ] );
>     q := YonedaProduct( Opposite( C ), [ Opposite( y ), Opposite( x ), Opposite( y ) ], 0, 0, a, b );
>     Assert( 0, q = p );
>     Assert( 0, YonedaProduct( C, [ x, y, x ], 1, 2, [], [] ) = [] );
>     for n in [ 1 .. 3 ] do
>         seq := ExtensionFromCoefficients( C, x, y, n, [] );
>         Assert( 0, Length( seq ) = n+1 and CoefficientsOfExtension( C, x, y, n, seq ) = [] );
>     od;
> end;;
gap> checkProducts( HomalgFieldOfRationals( ) );
gap> checkProducts( HomalgRingOfIntegers( 2 ) );
gap> STOP_TEST( "YonedaProduct", 1 );
