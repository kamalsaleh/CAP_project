# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "ARNeighbours" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> x := 1 / C;;
gap> [ AuslanderReitenPredecessors( x ), AuslanderReitenSuccessors( x ) ];
[ [ ], [ ] ]
gap> AuslanderReitenPredecessors( Opposite( x ) );
[  ]
gap> W := WrapperCategory( C, rec( ) );;
gap> AuslanderReitenSuccessors( ObjectConstructor( W, x ) );
[  ]
gap> STOP_TEST( "ARNeighbours", 1 );
