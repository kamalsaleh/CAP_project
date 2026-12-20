# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> START_TEST( "TruncatedYonedaCategory" );
gap> checkYoneda := function( k, d )
>     local C, Y, F, P, x, y, f, u, v, b, i, p, id;
>     C := CategoryOfRows( k );
>     Y := TruncatedYonedaCategory( C, d : FinalizeCategory := false );
>     Assert( 0, not IsFinalized( Y ) );
>     Finalize( Y );
>     F := DegreeZeroYonedaEmbedding( Y );
>     P := DegreeZeroYonedaProjection( Y );
>     x := ObjectConstructor( Y, 1 / C );
>     y := ApplyFunctor( F, 2 / C );
>     Assert( 0, DirectSum( [ x, x ] ) = y and IsZeroForObjects( ZeroObject( Y ) ) );
>     Assert( 0, IsHomFiniteLinearCategory( Y ) and YonedaTruncationDegree( Y ) = d );
>     Assert( 0, YonedaExtDimensions( x, y ) = Concatenation( [ 2 ], ListWithIdenticalEntries( d, 0 ) ) );
>     b := BasisOfExternalHom( x, y );
>     Assert( 0, List( b, CoefficientsOfMorphism ) = One( k ) * IdentityMat( 2 ) );
>     f := BasisOfExternalHom( C, 1 / C, 2 / C )[1];
>     Assert( 0, ApplyFunctor( P, ApplyFunctor( F, f ) ) = f );
>     Assert( 0, IsWellDefined( b[1] ) and IsWellDefined( x ) );
>     id := IdentityMorphism( y );
>     u := InjectionOfCofactorOfDirectSum( [x,x], 1 );
>     v := ProjectionInFactorOfDirectSum( [x,x], 1 );
>     Assert( 0, PreCompose( u, v ) = IdentityMorphism( x ) );
>     i := InjectionOfCofactorOfDirectSum( [x,x], 2 );
>     p := ProjectionInFactorOfDirectSum( [x,x], 2 );
>     Assert( 0, PreCompose( v, u ) + PreCompose( p, i ) = id );
>     Assert( 0, IsZeroForMorphisms( u - u ) and IsZeroForMorphisms( PreCompose( i, v ) ) );
>     Assert( 0, Length( CertifiedAdditiveGenerators( Y ) ) = 1 );
>     Assert( 0, IsEmpty( BasisOfRadicalOfExternalHom( x, x ) ) );
> end;;
gap> checkYoneda( HomalgFieldOfRationals( ), 0 );
gap> checkYoneda( HomalgRingOfIntegers( 2 ), 2 );
gap> TruncatedYonedaCategory( CategoryOfRows( HomalgFieldOfRationals( ) ), -1 );
Error, the truncation degree must be nonnegative
gap> STOP_TEST( "TruncatedYonedaCategory", 1 );
