# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "NilpotencyIndex" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> k := HomalgFieldOfRationals( );;
gap> C := CategoryOfRows( k );; x := 3 / C;;
gap> f := MorphismConstructor( C, x, HomalgMatrix( [ [ 0, 1, 0 ], [ 0, 0, 1 ], [ 0, 0, 0 ] ], 3, 3, k ), x );;
gap> maps := [ f, PreCompose( f, f ), ZeroMorphism( x, x ), IdentityMorphism( 0 / C ), IdentityMorphism( x ), f + IdentityMorphism( x ) ];;
gap> List( maps, NilpotencyIndexOfEndomorphismOrFail );
[ 3, 2, 1, 1, fail, fail ]
gap> List( maps, IsNilpotentEndomorphism );
[ true, true, true, true, false, false ]
gap> List( maps, m -> NilpotencyIndexOfEndomorphismOrFail( Opposite( m ) ) );
[ 3, 2, 1, 1, fail, fail ]

gap> y := 6 / C;;
gap> m := NullMat( 6, 6 );;
gap> for j in [ 1 .. 5 ] do m[j][j+1] := 1; od;
gap> NilpotencyIndexOfEndomorphismOrFail( C, MorphismConstructor( C, y, HomalgMatrix( m, 6, 6, k ), y ) );
6
gap> STOP_TEST( "NilpotencyIndex", 1 );
