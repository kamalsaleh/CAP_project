# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "RadicalLayers" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> x := 1 / C;;
gap> RadicalNilpotencyCertificate( C, [ x ] );
[ [  ] ]
gap> IsValidRadicalNilpotencyCertificate( C, [ x ], [ [ IdentityMorphism( x ) ], [ ] ] );
false
gap> IsValidRadicalNilpotencyCertificate( Opposite( C ), [ Opposite( x ) ], [ [ ] ] );
true
gap> IsValidRadicalNilpotencyCertificate( C, [ ], [ [ ] ] );
true
gap> STOP_TEST( "RadicalLayers", 1 );
