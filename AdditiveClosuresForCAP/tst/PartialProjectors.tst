# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "PartialProjectors" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> D := CreateCapCategory( "Undecided projectors" );;
gap> AddIsCongruentForMorphisms( D, { cat, f, g } -> IsIdenticalObj( f, g ) );
gap> SetIsKrullSchmidtCategory( D, true );
gap> AddPrimitiveIdempotentsOfIdentityOrFail( D, { cat, x } -> fail );
gap> AddIsLocalEndomorphismRingOrFail( D, { cat, x } -> fail );
gap> AddIdempotentSplittingOrFail( D, function( cat, e ) Error( "Unexpected splitting" ); end );
gap> Finalize( D );;
gap> x := CreateCapCategoryObjectWithAttributes( D );;
gap> CanCompute( D, "KrullSchmidtDecompositionOfObject" );
false
gap> KrullSchmidtDecompositionOfObjectOrFail( D, x );
fail
gap> IsIndecomposableObjectOrFail( D, x );
fail
gap> STOP_TEST( "PartialProjectors" );
