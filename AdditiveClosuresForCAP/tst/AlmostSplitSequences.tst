# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "AlmostSplitSequences" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> x := 1 / C;;
gap> IsEpimorphism( MinimalRightAlmostSplitMorphism( x ) );
false
gap> IsMonomorphism( MinimalLeftAlmostSplitMorphism( x ) );
false
gap> [ AlmostSplitSequenceEndingInOrFail( x ), AlmostSplitSequenceStartingInOrFail( x ) ];
[ fail, fail ]
gap> [ AlmostSplitSequenceEndingInOrFail( Opposite( x ) ), AlmostSplitSequenceStartingInOrFail( Opposite( x ) ) ];
[ fail, fail ]
gap> STOP_TEST( "AlmostSplitSequences", 1 );
