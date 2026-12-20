# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "RadicalLayerCoordinates" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> x := 2 / C;; y := 1 / C;;
gap> basis := BasisOfRadicalLayerOfExternalHom( x, x, 0 );;
gap> Length( basis ) = 4 and basis[1] = IdentityMorphism( x );
true
gap> List( basis, f -> CoefficientsOfMorphismModuloNextRadicalPower( f, 0 ) ) = IdentityMat( 4 );
true
gap> f := BasisOfExternalHom( x, y )[1];;
gap> BasisOfRadicalLayerOfExternalHom( Opposite( y ), Opposite( x ), 0 ) =
>     List( BasisOfRadicalLayerOfExternalHom( x, y, 0 ), Opposite );
true
gap> CoefficientsOfMorphismModuloNextRadicalPower( Opposite( f ), 0 ) =
>     CoefficientsOfMorphismModuloNextRadicalPower( f, 0 );
true
gap> CoefficientsOfMorphismModuloNextRadicalPower( ZeroMorphism( x, y ), 2 );
[  ]
gap> BasisOfRadicalLayerOfExternalHom( ZeroObject( C ), ZeroObject( C ), 0 );
[  ]
gap> CoefficientsOfMorphismModuloNextRadicalPower( f, 2 );
Error, expected a morphism in the given radical power
gap> STOP_TEST( "RadicalLayerCoordinates", 1 );
