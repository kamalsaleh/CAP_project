# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "RadicalAdaptedBasis" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> x := 2 / C;; y := 1 / C;; z := ZeroObject( C );;
gap> BasisOfJacobsonRadicalOfEndomorphismAlgebra( x );
[  ]
gap> b := RadicalAdaptedBasisOfExternalHom( x, x );;
gap> List( b, CoefficientsOfMorphismInRadicalAdaptedBasis ) = IdentityMat( 4 );
true
gap> List( b, RadicalDegreeOfMorphism );
[ 0, 0, 0, 0 ]
gap> f := BasisOfExternalHom( x, y )[1];;
gap> RadicalLayersOfExternalHom( Opposite( y ), Opposite( x ) ) = [ List( RadicalAdaptedBasisOfExternalHom( x, y ), Opposite ) ];
true
gap> CoefficientsOfMorphismInRadicalAdaptedBasis( Opposite( f ) ) = CoefficientsOfMorphismInRadicalAdaptedBasis( f );
true
gap> RadicalDegreeOfMorphism( ZeroMorphism( x, y ) ) = infinity;
true
gap> RadicalAdaptedBasisOfExternalHom( x, z );
[  ]
gap> CoefficientsOfMorphismInRadicalAdaptedBasis( ZeroMorphism( z, y ) );
[  ]
gap> STOP_TEST( "RadicalAdaptedBasis", 1 );
