# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "RadicalGenerators" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> A := RingAsCategory( HomalgFieldOfRationals( ) );;
gap> C := AdditiveClosure( A );;
gap> generators := AdditiveGenerators( C );;
gap> List( generators, ObjectList ) = List( SetOfObjectsOfCategory( A ), a -> [ a ] );
true
gap> x := DirectSum( C, [ generators[1], generators[1] ] );;
gap> IsEmpty( BasisOfRadicalPowerOfExternalHom( x, x, 2 ) );
true
gap> Length( BasisOfRadicalPowerOfExternalHom( x, x, 0 ) );
4
gap> [ IsInRadical( IdentityMorphism( x ) ), IsInRadicalPower( ZeroMorphism( x, x ), 2 ) ];
[ false, true ]
gap> IsEmpty( BasisOfRadicalOfExternalHom( x, ZeroObject( C ) ) );
true
gap> STOP_TEST( "RadicalGenerators", 1 );
