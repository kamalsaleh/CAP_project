gap> START_TEST( "HomFiniteLinearCategory" );
gap> LoadPackage( "CAP", false );;

# The specialization inherits the existing constructive interface.
gap> ListOfDefiningOperations( "IsHomFiniteLinearCategory" ) =
>    ListOfDefiningOperations( "IsLinearCategoryOverCommutativeRingWithFinitelyGeneratedFreeExternalHoms" );
true
gap> C := CreateCapCategory( "Hom-finite" );;
gap> SetIsHomFiniteLinearCategory( C, true );
gap> IsLinearCategoryOverCommutativeRingWithFinitelyGeneratedFreeExternalHoms( C );
true

# The default terminal category uses the integers as its chosen scalars.
gap> T := TerminalCategoryWithMultipleObjects( );;
gap> IsLinearCategoryOverCommutativeRingWithFinitelyGeneratedFreeExternalHoms( T )
>    and not ( HasIsHomFiniteLinearCategory( T ) and IsHomFiniteLinearCategory( T ) );
true
gap> STOP_TEST( "HomFiniteLinearCategory", 1 );
