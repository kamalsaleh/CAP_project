gap> START_TEST( "DimensionFromHomomorphismStructure" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;

# Only supply the Hom object and the distinguished object. With a
# two-dimensional distinguished object, the rank of the Hom object
# alone does not give the dimension of the external Hom.
gap> k := HomalgFieldOfRationals( );;
gap> make := function( field )
>     local C, R;
>     C := CreateCapCategory( "Hom structure" );
>     SetCommutativeSemiringOfLinearCategory( C, k );
>     SetIsHomFiniteLinearCategory( C, true );
>     AddIsCongruentForMorphisms( C, { cat, f, g } -> IsIdenticalObj( f, g ) );
>     R := CategoryOfRows( field );
>     SetRangeCategoryOfHomomorphismStructure( C, R );
>     AddDistinguishedObjectOfHomomorphismStructure( C, cat -> 2 / R );
>     AddHomomorphismStructureOnObjects( C, { cat, a, b } -> 3 / R );
>     Finalize( C );
>     return C;
> end;;
gap> C := make( k );;
gap> x := CreateCapCategoryObjectWithAttributes( C );;
gap> [ CanCompute( C, "BasisOfExternalHom" ), DimensionOfExternalHom( C, x, x ) ];
[ false, 6 ]
gap> CanCompute( make( HomalgRingOfIntegers( 5 ) ), "DimensionOfExternalHom" );
false
gap> STOP_TEST( "DimensionFromHomomorphismStructure", 1 );
