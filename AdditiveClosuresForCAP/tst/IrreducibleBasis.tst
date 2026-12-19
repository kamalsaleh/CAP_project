# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "IrreducibleBasis" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> C := CategoryOfRows( HomalgFieldOfRationals() );;
gap> x := 2 / C;; y := 3 / C;;
gap> BasisOfIrreducibleMorphisms( x, y );
[  ]
gap> BasisOfIrreducibleMorphisms( Opposite( y ), Opposite( x ) );
[  ]
gap> BasisOfIrreducibleMorphisms( x, 0 / C );
[  ]
gap> STOP_TEST( "IrreducibleBasis", 1 );
