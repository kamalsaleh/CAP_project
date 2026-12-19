# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "ARCertificate" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> C := CategoryOfRows( HomalgRingOfIntegers( 11 ) : FinalizeCategory := false );;
gap> AddIndecomposableProjectiveObjects( C, cat -> [ 1 / cat ] );;
gap> AddIndecomposableInjectiveObjects( C, cat -> [ 1 / cat ] );;
gap> Finalize( C );;
gap> x := 1 / C;;
gap> cert := CompletenessCertificateFromInjectivesOrFail;;
gap> List( cert( C, [ x ] ), Length );
[ 1, 0, 0 ]
gap> List( CompletenessCertificateFromProjectivesOrFail( Opposite( C ), [ Opposite( x ) ] ), Length );
[ 1, 0, 0 ]
gap> [ cert( C, [ ] ), cert( C, [ x, x ] ), cert( C, [ 2 / C ] ) ];
[ fail, fail, fail ]
gap> STOP_TEST( "ARCertificate", 1 );
