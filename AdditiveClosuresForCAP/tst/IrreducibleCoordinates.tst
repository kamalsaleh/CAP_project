# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "IrreducibleCoordinates" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> C := CategoryOfRows( HomalgFieldOfRationals() );;
gap> f := ZeroMorphism( 2 / C, 3 / C );;
gap> CoefficientsOfMorphismModuloRadicalSquare( f );
[  ]
gap> CoefficientsOfMorphismModuloRadicalSquare( Opposite( f ) );
[  ]
gap> CoefficientsOfMorphismModuloRadicalSquare( IdentityMorphism( 1 / C ) );
Error, expected a radical morphism
gap> STOP_TEST( "IrreducibleCoordinates", 1 );
