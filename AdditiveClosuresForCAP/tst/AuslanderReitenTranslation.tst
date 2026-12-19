# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "AuslanderReitenTranslation" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> x := 1 / C;;
gap> [ AuslanderReitenTranslateOrFail( C, x ), InverseAuslanderReitenTranslateOrFail( C, x ) ];
[ fail, fail ]
gap> [ AuslanderReitenTranslateOrFail( Opposite( x ) ), InverseAuslanderReitenTranslateOrFail( Opposite( x ) ) ];
[ fail, fail ]
gap> W := WrapperCategory( C, rec( ) );;
gap> y := ObjectConstructor( W, x );;
gap> [ AuslanderReitenTranslateOrFail( y ), InverseAuslanderReitenTranslateOrFail( y ) ];
[ fail, fail ]
gap> STOP_TEST( "AuslanderReitenTranslation", 1 );
