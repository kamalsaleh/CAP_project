# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "IrrAdditiveClosure" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> A := RingAsCategory( HomalgFieldOfRationals( ) );;
gap> C := AdditiveClosure( A );;
gap> generators := AdditiveGenerators( C );;
gap> List( generators, ObjectList ) = List( SetOfObjectsOfCategory( A ), a -> [ a ] );
true
gap> x := DirectSum( C, [ generators[1], generators[1] ] );;
gap> BasisOfIrreducibleMorphisms( x, x );
[  ]
gap> CoefficientsOfMorphismModuloRadicalSquare( ZeroMorphism( x, x ) );
[  ]
gap> CoefficientsOfMorphismModuloRadicalSquare( ZeroMorphism( ZeroObject( C ), x ) );
[  ]
gap> STOP_TEST( "IrrAdditiveClosure", 1 );
