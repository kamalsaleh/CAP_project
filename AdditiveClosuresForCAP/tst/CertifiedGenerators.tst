# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "CertifiedGenerators" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> C := CategoryOfRows( HomalgRingOfIntegers( 17 ) : FinalizeCategory := false );;
gap> AddIndecomposableProjectiveObjects( C, cat -> [ 1 / cat ] );;
gap> AddIndecomposableInjectiveObjects( C, cat -> [ 1 / cat ] );;
gap> Finalize( C );;
gap> x := 1 / C;;
gap> CertifiedAdditiveGeneratorsOrFail( C, 0 );
fail
gap> CertifiedAdditiveGeneratorsOrFail( C, 1 ) = [ x ];
true
gap> CertifiedAdditiveGeneratorsOrFail( Opposite( C ), 1 ) = [ Opposite( x ) ];
true

# A category with just the projective search must also work.
gap> D := CategoryOfRows( HomalgRingOfIntegers( 19 ) : FinalizeCategory := false );;
gap> AddIndecomposableProjectiveObjects( D, cat -> [ 1 / cat ] );;
gap> Finalize( D );;
gap> CertifiedAdditiveGeneratorsOrFail( D, 1 ) = [ 1 / D ];
true

# Even a completed traversal cannot bypass the checker.
gap> Bad := CategoryOfRows( HomalgRingOfIntegers( 23 ) : FinalizeCategory := false );;
gap> AddIndecomposableInjectiveObjects( Bad, cat -> [ 1 / cat ] );;
gap> AddCompletenessCertificateFromInjectivesOrFail( Bad, { cat, objects } -> [ [ ], [ ], [ ] ] );;
gap> Finalize( Bad );;
gap> IndecomposablesFromInjectivesOrFail( Bad, 1 ) = [ 1 / Bad ];
true
gap> CertifiedAdditiveGeneratorsOrFail( Bad, 1 );
fail
gap> STOP_TEST( "CertifiedGenerators", 1 );
