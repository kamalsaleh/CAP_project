gap> START_TEST( "DimensionOfExternalHom" );
gap> LoadPackage( "CAP", false );;

# Only the Hom data of the rational path category u -> v are needed.
gap> C := CreateCapCategory( "u -> v" );;
gap> SetCommutativeSemiringOfLinearCategory( C, Rationals );
gap> SetIsLinearCategoryOverCommutativeRingWithFinitelyGeneratedFreeExternalHoms( C, true );
gap> AddIsEqualForObjects( C, { cat, a, b } -> IsIdenticalObj( a, b ) );
gap> AddIsCongruentForMorphisms( C, { cat, f, g } -> IsIdenticalObj( f, g ) );
gap> u := CreateCapCategoryObjectWithAttributes( C );;
gap> v := CreateCapCategoryObjectWithAttributes( C );;
gap> AddBasisOfExternalHom( C, function( cat, a, b )
>     if IsIdenticalObj( a, v ) and IsIdenticalObj( b, u ) then
>         return [ ];
>     fi;
>     return [ CreateCapCategoryMorphismWithAttributes( cat, a, b ) ];
> end );
gap> Finalize( C );;
gap> [ DimensionOfExternalHom( C, u, v ), DimensionOfExternalHom( v, u ) ];
[ 1, 0 ]
gap> D := Opposite( C : only_primitive_operations := false );;
gap> [ DimensionOfExternalHom( D, Opposite( u ), Opposite( v ) ),
>      DimensionOfExternalHom( D, Opposite( v ), Opposite( u ) ) ];
[ 0, 1 ]
gap> STOP_TEST( "DimensionOfExternalHom", 1 );
