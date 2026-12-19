# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "PartialPrimitivity" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> x := 2 / C;; e := PrimitiveIdempotentsOfIdentity( x )[1];;
gap> List( [ e, IdentityMorphism( x ), ZeroMorphism( x, x ), 2*e ], IsPrimitiveIdempotentMorphismOrFail );
[ true, false, false, false ]

# An undecided test must not set the boolean property.
gap> D := CategoryOfRows( HomalgRingOfIntegers( 5 ) : FinalizeCategory := false );;
gap> AddIsPrimitiveIdempotentMorphismOrFail( D, { cat, f } -> fail );
gap> Finalize( D );;
gap> f := IdentityMorphism( 1 / D );;
gap> [ IsPrimitiveIdempotentMorphismOrFail( D, f ), HasIsPrimitiveIdempotentMorphism( f ) ];
[ fail, false ]
gap> IsPrimitiveIdempotentMorphismOrFail( Opposite( f ) );
fail
gap> W := WrapperCategory( D, rec( ) );;
gap> IsPrimitiveIdempotentMorphismOrFail( IdentityMorphism( ObjectConstructor( W, 1 / D ) ) );
fail
gap> P := ProductCategory( [ C, D ] );;
gap> z := ZeroMorphism( Source( f ), Source( f ) );;
gap> List( [ [ e, z ], [ e, f ], [ ZeroMorphism( x, x ), f ] ],
>     pair -> IsPrimitiveIdempotentMorphismOrFail( ProductCategoryMorphism( P, pair ) ) );
[ true, false, fail ]
gap> STOP_TEST( "PartialPrimitivity", 1 );
