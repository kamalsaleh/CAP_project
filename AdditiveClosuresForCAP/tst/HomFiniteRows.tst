gap> START_TEST( "HomFiniteRows" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> fields := [ HomalgFieldOfRationals( ), HomalgRingOfIntegers( 5 ) ];;
gap> rows := List( fields, CategoryOfRows );;
gap> ForAll( rows, C -> HasIsHomFiniteLinearCategory( C ) and IsHomFiniteLinearCategory( C ) );
true
gap> ForAll( rows, C -> IsHomFiniteLinearCategory( Opposite( C ) ) );
true
gap> Zrows := CategoryOfRows( HomalgRingOfIntegers( ) );;
gap> IsLinearCategoryOverCommutativeRingWithFinitelyGeneratedFreeExternalHoms( Zrows )
>    and not ( HasIsHomFiniteLinearCategory( Zrows ) and IsHomFiniteLinearCategory( Zrows ) );
true
gap> CanCompute( CategoryOfRows( HomalgRingOfIntegers( ) ), "DimensionOfExternalHom" );
false
gap> STOP_TEST( "HomFiniteRows", 1 );
