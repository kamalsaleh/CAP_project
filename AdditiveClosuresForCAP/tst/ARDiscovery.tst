# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "ARDiscovery" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> C := CategoryOfRows( HomalgRingOfIntegers( 7 ) : FinalizeCategory := false );;
gap> AddIndecomposableProjectiveObjects( C, cat -> [ 1 / cat ] );;
gap> AddIndecomposableInjectiveObjects( C, cat -> [ 1 / cat ] );;
gap> Finalize( C );;
gap> x := 1 / C;;
gap> IndecomposablesFromInjectivesOrFail( C, 1 ) = [ x ];
true
gap> IndecomposablesFromProjectivesOrFail( C, infinity ) = [ x ];
true
gap> IndecomposablesFromInjectivesOrFail( Opposite( C ), 0 );
fail
gap> IndecomposablesFromProjectivesOrFail( Opposite( C ), 1 ) = [ Opposite( x ) ];
true
gap> STOP_TEST( "ARDiscovery", 1 );
