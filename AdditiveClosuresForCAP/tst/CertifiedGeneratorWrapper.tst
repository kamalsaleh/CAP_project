# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "CertifiedGeneratorWrapper" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> C := CategoryOfRows( HomalgRingOfIntegers( 29 ) : FinalizeCategory := false );;
gap> AddIndecomposableProjectiveObjects( C, cat -> [ 1 / cat ] );;
gap> AddIndecomposableInjectiveObjects( C, cat -> [ 1 / cat ] );;
gap> Finalize( C );;
gap> x := 1 / C;;
gap> wrap := CategoryWithCertifiedAdditiveGeneratorsOrFail;;
gap> wrap( C, 0 );
fail
gap> W := wrap( C, 1 );;
gap> IsFinalized( W ) and IsIdenticalObj( ModelingCategory( W ), C );
true
gap> AdditiveGenerators( W ) = [ ApplyFunctor( WrappingFunctor( W ), x ) ];
true
gap> AdditiveGenerators( Opposite( W ) ) = [ Opposite( x / W ) ];
true
gap> L := [ x ];; w := CompletenessCertificateFromProjectivesOrFail( C, L );;
gap> D := wrap( C, L, w );;
gap> L[1] := 2 / C;;
gap> List( AdditiveGenerators( D ), ObjectDatum ) = [ x ];
true
gap> [ wrap( C, L, w ), wrap( C, [ x ], [ [ ], [ ], [ ] ] ), wrap( C, [ x / W ], w ) ];
[ fail, fail, fail ]
gap> STOP_TEST( "CertifiedGeneratorWrapper", 1 );
