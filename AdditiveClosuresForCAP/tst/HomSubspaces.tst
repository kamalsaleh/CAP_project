# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> START_TEST( "HomSubspaces" );
gap> checkSubspaces := function( C, x, y, b )
>     local f, g, zero, generators;
>     f := b[1];
>     g := b[2];
>     zero := ZeroMorphism( C, x, y );
>     generators := [ zero, f, f, -f ];
>     Assert( 0, BasisOfSpanOfMorphisms( C, x, y, [] ) = [] );
>     Assert( 0, BasisOfSpanOfMorphisms( C, x, y, Concatenation( generators, b ) ) = b );
>     Assert( 0, BasisOfComplementOfSubspaceOfExternalHom( C, x, y, generators, [ f, f+g, g ] ) = [ f+g ] );
>     Assert( 0, CoefficientsOfMorphismModuloSubspace( C, g, generators, [ f+g ] ) = [ One( CoefficientsOfMorphism( C, f )[1] ) ] );
>     Assert( 0, CoefficientsOfMorphismModuloSubspace( C, f, generators, [] ) = [] );
>     Assert( 0, CoefficientsOfMorphismModuloSubspace( C, zero, [], [] ) = [] );
> end;;
gap> for k in [ HomalgFieldOfRationals( ), HomalgRingOfIntegers( 2 ) ] do
>     C := CategoryOfRows( k );
>     x := 1 / C;
>     y := 2 / C;
>     b := BasisOfExternalHom( C, x, y );
>     z := ZeroMorphism( C, ZeroObject( C ), x );
>     Assert( 0, CoefficientsOfMorphismModuloSubspace( C, z, [ z ], [] ) = [] );
>     checkSubspaces( C, x, y, b );
>     checkSubspaces( Opposite( C ), Opposite( y ), Opposite( x ), List( b, Opposite ) );
>     Assert( 0, ComponentsOfMinimalRightAlmostSplitMorphism( C, x ) = [] );
>     Assert( 0, ComponentsOfMinimalLeftAlmostSplitMorphism( C, x ) = [] );
> od;
gap> STOP_TEST( "HomSubspaces", 1 );
