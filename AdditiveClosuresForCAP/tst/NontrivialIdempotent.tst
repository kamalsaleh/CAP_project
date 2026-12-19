# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "NontrivialIdempotent" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> List( [ 0, 1 ], n -> NontrivialIdempotentOfObjectOrFail( C, n / C ) );
[ fail, fail ]
gap> x := 3 / C;;
gap> e := NontrivialIdempotentOfObjectOrFail( x );;
gap> IsIdempotent( e ) and not IsZeroForMorphisms( e ) and not IsOne( e );
true
gap> D := Opposite( C );;
gap> IsIdempotent( NontrivialIdempotentOfObjectOrFail( D, Opposite( x ) ) );
true
gap> NontrivialIdempotentOfObjectOrFail( Opposite( 1 / C ) );
fail
gap> W := WrapperCategory( C, rec( ) );;
gap> NontrivialIdempotentOfObjectOrFail( ObjectConstructor( W, 1 / C ) );
fail
gap> IsIdempotent( NontrivialIdempotentOfObjectOrFail( ObjectConstructor( W, x ) ) );
true
gap> STOP_TEST( "NontrivialIdempotent", 1 );
