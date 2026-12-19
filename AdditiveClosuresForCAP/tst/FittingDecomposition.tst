# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "FittingDecomposition" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> k := HomalgFieldOfRationals( );; C := CategoryOfRows( k );; x := 3 / C;;
gap> f := MorphismConstructor( C, x, HomalgMatrix( [ [ 3, 1, 0 ], [ 0, 0, 1 ], [ 0, 0, 0 ] ], 3, 3, k ), x );;
gap> d := FittingDecomposition( C, f );;
gap> FittingDecompositionOrFail( f ) = d;
true
gap> List( d[1], i -> RankOfObject( Source( i ) ) );
[ 1, 2 ]
gap> entry := { j, l } -> PreCompose( PreCompose( d[1][j], f ), d[2][l] );;
gap> [ IsAutomorphism( entry( 1, 1 ) ), NilpotencyIndexOfEndomorphismOrFail( entry( 2, 2 ) ),
>       IsZeroForMorphisms( entry( 1, 2 ) ), IsZeroForMorphisms( entry( 2, 1 ) ) ];
[ true, 2, true, true ]
gap> Sum( ListN( d[2], d[1], { p, i } -> PreCompose( p, i ) ) ) = IdentityMorphism( x );
true
gap> List( [ IdentityMorphism( x ), ZeroMorphism( x, x ), IdentityMorphism( 0 / C ) ],
>     g -> List( FittingDecomposition( g )[1], i -> RankOfObject( Source( i ) ) ) );
[ [ 3, 0 ], [ 0, 3 ], [ 0, 0 ] ]
gap> List( FittingDecomposition( Opposite( f ) ), row -> List( row, Opposite ) ) = [ d[2], d[1] ];
true
gap> STOP_TEST( "FittingDecomposition", 1 );
