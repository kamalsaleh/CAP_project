gap> START_TEST( "DimensionOfExternalHom" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> rows := List( [ HomalgFieldOfRationals( ), HomalgRingOfIntegers( 5 ) ], CategoryOfRows );;
gap> ForAll( rows, C -> "DimensionOfExternalHom" in ListPrimitivelyInstalledOperationsOfCategory( C ) );
true
gap> List( rows, C -> List( [ 0, 1, 3 ], n -> DimensionOfExternalHom( C, 2 / C, n / C ) ) );
[ [ 0, 2, 6 ], [ 0, 2, 6 ] ]
gap> ForAll( rows, C -> DimensionOfExternalHom( 2 / C, 3 / C ) = Length( BasisOfExternalHom( C, 2 / C, 3 / C ) ) );
true
gap> STOP_TEST( "DimensionOfExternalHom", 1 );
