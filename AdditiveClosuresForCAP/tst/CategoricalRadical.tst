# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "CategoricalRadical" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> check := function( k )
>     local C, x, y, f;
>     C := CategoryOfRows( k );
>     x := 2 / C;
>     y := 3 / C;
>     Assert( 0, IsEmpty( BasisOfRadicalOfExternalHom( C, x, x ) ) );
>     Assert( 0, IsEmpty( BasisOfRadicalOfExternalHom( x, y ) ) );
>     Assert( 0, IsEmpty( BasisOfRadicalOfExternalHom( 0 / C, x ) ) );
>     f := BasisOfExternalHom( x, y )[1];
>     Assert( 0, not IsInRadical( C, f ) and not IsInRadical( Opposite( f ) ) );
>     Assert( 0, IsInRadical( ZeroMorphism( x, y ) ) );
>     Assert( 0, IsEmpty( BasisOfRadicalOfExternalHom( Opposite( y ), Opposite( x ) ) ) );
> end;;
gap> check( HomalgFieldOfRationals( ) );
gap> check( HomalgRingOfIntegers( 2 ) );
gap> CanCompute( CategoryOfRows( HomalgRingOfIntegers( ) ), "BasisOfRadicalOfExternalHom" );
false
gap> STOP_TEST( "CategoricalRadical", 1 );
