# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "ARClosure" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> x := 1 / C;;
gap> AuslanderReitenPredecessorClosureOrFail( C, [ x, x ], 1 ) = [ x ];
true
gap> AuslanderReitenSuccessorClosureOrFail( C, [ ], 0 );
[  ]
gap> AuslanderReitenPredecessorClosureOrFail( C, [ x ], 0 );
fail
gap> D := Opposite( C );; y := Opposite( x );;
gap> AuslanderReitenSuccessorClosureOrFail( D, [ y ], infinity ) = [ y ];
true
gap> AuslanderReitenSuccessorClosureOrFail( D, [ y ], 0 );
fail
gap> W := WrapperCategory( C, rec( ) );; w := ObjectConstructor( W, x );;
gap> AuslanderReitenPredecessorClosureOrFail( W, [ w ], 0 );
fail
gap> STOP_TEST( "ARClosure", 1 );
