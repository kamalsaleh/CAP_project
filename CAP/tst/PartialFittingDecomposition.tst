gap> START_TEST( "PartialFittingDecomposition" );
gap> LoadPackage( "CAP", false );;
gap> C := CreateCapCategory( "partial Fitting splittings" );;
gap> AddIsEqualForObjects( C, { cat, a, b } -> IsIdenticalObj( a, b ) );
gap> AddIsCongruentForMorphisms( C, { cat, f, g } -> IsIdenticalObj( f, g ) );
gap> x := CreateCapCategoryObjectWithAttributes( C );;
gap> arrow := function( ) return CreateCapCategoryMorphismWithAttributes( C, x, x ); end;;
gap> e := arrow( );; q := arrow( );; one := arrow( );;
gap> AddFittingIdempotent( C, { cat, f } -> e );
gap> AddIdentityMorphism( C, { cat, a } -> one );
gap> AddSubtractionForMorphisms( C, { cat, f, g } -> q );
gap> calls := [ ];;
gap> AddIdempotentSplittingOrFail( C, function( cat, f )
>     Add( calls, f );
>     if IsIdenticalObj( f, e ) then return [ e, e ]; fi;
>     return fail;
> end );
gap> Finalize( C );;
gap> [ CanCompute( C, "FittingDecomposition" ), FittingDecompositionOrFail( e ), calls = [ e, q ] ];
[ false, fail, true ]

# Dualize a primitive decomposition without using a splitting method.
gap> B := CreateCapCategory( "supplied Fitting decompositions" );;
gap> AddIsEqualForObjects( B, { cat, a, b } -> IsIdenticalObj( a, b ) );
gap> AddIsCongruentForMorphisms( B, { cat, f, g } -> IsIdenticalObj( f, g ) );
gap> a := CreateCapCategoryObjectWithAttributes( B );;
gap> maps := List( [ 1 .. 6 ], j -> CreateCapCategoryMorphismWithAttributes( B, a, a ) );;
gap> AddFittingDecompositionOrFail( B, function( cat, f )
>     if IsIdenticalObj( f, maps[6] ) then return fail; fi;
>     return [ maps{[1,2]}, maps{[3,4]} ];
> end );
gap> Finalize( B );;
gap> D := Opposite( B : only_primitive_operations := true );;
gap> d := FittingDecompositionOrFail( D, Opposite( maps[5] ) );;
gap> List( d, row -> List( row, Opposite ) ) = [ maps{[3,4]}, maps{[1,2]} ];
true
gap> FittingDecompositionOrFail( Opposite( maps[6] ) );
fail
gap> STOP_TEST( "PartialFittingDecomposition", 1 );
