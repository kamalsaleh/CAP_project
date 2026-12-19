# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "AlmostSplitMorphisms" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> IsCategoryWithRightAlmostSplitMorphisms( C ) and IsCategoryWithLeftAlmostSplitMorphisms( C );
true
gap> x := 1 / C;;
gap> p := MinimalRightAlmostSplitMorphism( x );;
gap> u := MinimalLeftAlmostSplitMorphism( x );;
gap> [ IsZeroForObjects( Source( p ) ), Range( p ) = x, Source( u ) = x, IsZeroForObjects( Range( u ) ) ];
[ true, true, true, true ]
gap> [ IsSplitEpimorphism( p ), IsSplitMonomorphism( u ) ];
[ false, false ]
gap> MinimalRightAlmostSplitMorphism( Opposite( x ) ) = Opposite( u );
true
gap> MinimalLeftAlmostSplitMorphism( Opposite( x ) ) = Opposite( p );
true
gap> MinimalRightAlmostSplitMorphism( 2 / C );
Error, expected an indecomposable object
gap> STOP_TEST( "AlmostSplitMorphisms", 1 );
