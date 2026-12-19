# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "FiniteRepresentationType" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> x := 1 / C;;
gap> "AdditiveGenerators" in ListOfDefiningOperations( "IsOfFiniteRepresentationType" );
true
gap> D := CreateCapCategory( "Finite representation type" );;
gap> SetIsOfFiniteRepresentationType( D, true );;
gap> SetIsHomFiniteLinearCategory( D, true );;
gap> IsKrullSchmidtCategory( D ) and IsCategoryWithRightAlmostSplitMorphisms( D ) and IsCategoryWithLeftAlmostSplitMorphisms( D );
true
gap> AddIsCongruentForMorphisms( D, { cat, f, g } -> IsIdenticalObj( f, g ) );;
gap> Finalize( D );;
gap> CanCompute( D, "AdditiveGenerators" );
false
gap> IsOfFiniteRepresentationType( Opposite( D ) );
true
gap> STOP_TEST( "FiniteRepresentationType", 1 );
