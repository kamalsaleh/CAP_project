gap> START_TEST( "boolean_operations_in_ProductCategory" );

#
gap> LoadPackage( "CAP", false );
true

#
gap> C := FiniteSkeletalDiscreteCategory( [ "a" ] );;
gap> D := FiniteSkeletalDiscreteCategory( [ "b" ] );;
gap> a := "a" / C;;
gap> b := "b" / D;;
gap> P := ProductCategory( [ C, D ] );;
gap> IsWellDefinedForObjects( ProductCategoryObject( P, [ a, b ] ) );
true
gap> IsWellDefinedForObjects( ProductCategoryObject( P, [ b, a ] ) );
false
gap> IsWellDefinedForObjects( ProductCategoryObject( P, [ a ] ) );
false

# Binary predicates must accept both component arguments.
gap> p := ProductCategoryObject( P, [ a, b ] );;
gap> p_copy := CreateCapCategoryObjectWithAttributes( P, Components, [ a, b ], Length, 2 );;
gap> IsIdenticalObj( p, p_copy );
false
gap> IsEqualForObjects( p, p_copy );
true
gap> f := ProductCategoryMorphism( P, [ IdentityMorphism( a ), IdentityMorphism( b ) ] );;

# The identity on Source( f ) lifts f through itself.
gap> IsLiftable( f, f );
true
gap> IsColiftable( f, f );
true

# This predicate has three cell arguments.
gap> IsWellDefinedForMorphismsWithGivenSourceAndRange( p, f, p );
true

#
gap> STOP_TEST( "boolean_operations_in_ProductCategory" );

