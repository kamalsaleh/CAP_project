# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "CategoricalRadicalPowers" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> x := 1 / C;; y := 2 / C;; f := BasisOfExternalHom( x, y )[1];;
gap> [ CanCompute( C, "AdditiveGenerators" ), CanCompute( C, "SetOfObjectsOfCategory" ) ];
[ true, false ]
gap> List( [ 0, 1, 2, 100000 ], n -> Length( BasisOfRadicalPowerOfExternalHom( C, x, y, n ) ) );
[ 2, 0, 0, 0 ]
gap> List( [ 0, 1, 2 ], n -> IsInRadicalPower( f, n ) );
[ true, false, false ]
gap> IsInRadicalPower( ZeroMorphism( x, y ), 3 );
true
gap> op := BasisOfRadicalPowerOfExternalHom( Opposite( y ), Opposite( x ), 0 );;
gap> Length( op ) = 2 and ForAll( op, g -> Source( g ) = Opposite( y ) and Range( g ) = Opposite( x ) );
true
gap> IsInRadicalPower( Opposite( f ), 2 );
false
gap> STOP_TEST( "CategoricalRadicalPowers", 1 );
