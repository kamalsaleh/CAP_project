# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> START_TEST( "YonedaProduct" );
gap> checkProducts := function( k )
>     local C, x, y, f, g, a, b, p, q, seq, n, d, e, h, dual;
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
>     Assert( 0, YonedaProductWithGivenProjectiveResolutionSteps( C, g, f, [], [] ) = [ PreCompose( g, f ) ] );
>     d := ProjectiveResolutionStep( C, x );
>     e := ProjectiveResolutionStep( C, y );
>     h := ZeroMorphism( C, Source( e[1] ), x );
>     p := YonedaProductWithGivenProjectiveResolutionSteps( C, f, h, [ d ], [ e ] );
>     Assert( 0, Length( p ) = 3 and PreCompose( p[1], e[2] ) = PreCompose( d[2], f ) );
>     Assert( 0, PreCompose( p[2], e[1] ) = PreCompose( d[1], p[1] ) );
>     dual := pair -> [ List( Reversed( pair ), Opposite ) ];
>     q := YonedaProductWithGivenInjectiveResolutionSteps( Opposite( C ),
>         Opposite( h ), Opposite( f ), dual( e ), dual( d ) );
>     Assert( 0, q = List( p, Opposite ) );
>     for n in [ 1 .. 3 ] do
>         seq := ExtensionFromCoefficients( C, x, y, n, [] );
>         Assert( 0, Length( seq ) = n+1 and CoefficientsOfExtension( C, x, y, n, seq ) = [] );
>     od;
> end;;
gap> checkProducts( HomalgFieldOfRationals( ) );
gap> checkProducts( HomalgRingOfIntegers( 2 ) );
gap> STOP_TEST( "YonedaProduct", 1 );
