# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "ARCertificateVerification" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> C := CategoryOfRows( HomalgRingOfIntegers( 13 ) : FinalizeCategory := false );;
gap> AddIndecomposableProjectiveObjects( C, cat -> [ 1 / cat ] );;
gap> AddIndecomposableInjectiveObjects( C, cat -> [ 1 / cat ] );;
gap> Finalize( C );;
gap> x := 1 / C;;
gap> w := CompletenessCertificateFromInjectivesOrFail( C, [ x ] );;
gap> verify := IsValidCompletenessCertificateFromInjectives;;
gap> verify( C, [ x ], w );
true
gap> verify( C, [ x ], [ [ ZeroMorphism( x, x ) ], [ ], [ ] ] );
false
gap> verify( C, [ x ], [ [ ], [ ], [ ] ] );
false
gap> verify( C, [ x ], [ w[1], w[2] ] );
false
gap> D := Opposite( C );; y := Opposite( x );;
gap> IsValidCompletenessCertificateFromProjectives( D, [ y ], [ [ IdentityMorphism( y ) ], [ ], [ ] ] );
true
gap> STOP_TEST( "ARCertificateVerification", 1 );
