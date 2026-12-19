# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "OrthogonalIdempotents" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> x := 3 / C;; es := PrimitiveIdempotentsOfIdentity( x );;
gap> coarse := [ es[1] + es[2], es[3] ];;
gap> List( [ es, coarse, [ es[1] ], [ ], [ IdentityMorphism( 1 / C ) ] ],
>     family -> IsCompleteFamilyOfOrthogonalIdempotents( x, family ) );
[ true, true, false, false, false ]
gap> List( [ es, coarse, Concatenation( es, [ ZeroMorphism( x, x ) ] ) ],
>     family -> IsCompleteFamilyOfPrimitiveOrthogonalIdempotents( C, x, family ) );
[ true, false, false ]
gap> IsCompleteFamilyOfPrimitiveOrthogonalIdempotents( 0 / C, [ ] );
true
gap> IsCompleteFamilyOfOrthogonalIdempotents( x, [ 2 * es[1], IdentityMorphism( x ) - 2 * es[1] ] );
false
gap> IsCompleteFamilyOfPrimitiveOrthogonalIdempotents( Opposite( x ), List( es, Opposite ) );
true

# In characteristic two completeness does not imply orthogonality.
gap> D := CategoryOfRows( HomalgRingOfIntegers( 2 ) );;
gap> y := 1 / D;;
gap> IsCompleteFamilyOfOrthogonalIdempotents( D, y, ListWithIdenticalEntries( 3, IdentityMorphism( y ) ) );
false
gap> STOP_TEST( "OrthogonalIdempotents", 1 );
