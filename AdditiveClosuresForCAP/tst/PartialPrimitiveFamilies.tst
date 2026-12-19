# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "PartialPrimitiveFamilies" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> verify := IsCompleteFamilyOfPrimitiveOrthogonalIdempotentsOrFail;;
gap> x := 3 / C;; es := PrimitiveIdempotentsOfIdentity( x );;
gap> [ verify( x, es ), verify( x, [ es[1] ] ), verify( 0 / C, [ ] ) ];
[ true, false, true ]

# An undecided corner cannot hide a decomposable one in either order.
gap> D := CategoryOfRows( HomalgRingOfIntegers( 7 ) : FinalizeCategory := false );;
gap> AddIsPrimitiveIdempotentMorphismOrFail( D, function( cat, e )
>     if IsPrimitiveIdempotentMorphism( cat, e ) then
>         return fail;
>     fi;
>     return false;
> end );
gap> Finalize( D );;
gap> y := 3 / D;; fs := PrimitiveIdempotentsOfIdentity( y );;
gap> coarse := [ fs[1], fs[2] + fs[3] ];;
gap> List( [ fs, coarse, Reversed( coarse ), [ fs[1] ], [ ] ], family -> verify( D, y, family ) );
[ fail, false, false, false, false ]
gap> verify( Opposite( y ), List( fs, Opposite ) );
fail
gap> P := ProductCategory( [ C, D ] );;
gap> a := ProductCategoryObject( P, [ x, y ] );;
gap> left := List( es, e -> ProductCategoryMorphism( P, [ e, ZeroMorphism( y, y ) ] ) );;
gap> right := List( fs, f -> ProductCategoryMorphism( P, [ ZeroMorphism( x, x ), f ] ) );;
gap> verify( a, Concatenation( left, right ) );
fail
gap> verify( a, ListN( left, right, { l, r } -> l+r ) );
false
gap> STOP_TEST( "PartialPrimitiveFamilies", 1 );
