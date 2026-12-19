gap> START_TEST( "KrullSchmidtDecompositionOfObjectOrFail" );
gap> LoadPackage( "CAP", false );;

# Only the first object has a complete family of constructible retracts.
gap> C := CreateCapCategory( "partial decompositions" );;
gap> SetIsAdditiveCategory( C, true );
gap> SetIsCategoryWithSemiperfectEndomorphismRings( C, true );
gap> AddIsEqualForObjects( C, { cat, a, b } -> IsIdenticalObj( a, b ) );
gap> AddIsCongruentForMorphisms( C, { cat, f, g } -> IsIdenticalObj( f, g ) );
gap> obj := function( ) return CreateCapCategoryObjectWithAttributes( C ); end;;
gap> x := obj( );; y := obj( );; z := obj( );; u := obj( );;
gap> arrow := { a, b } -> CreateCapCategoryMorphismWithAttributes( C, a, b );;
gap> ex := List( [ 1, 2 ], j -> arrow( x, x ) );;
gap> ey := List( [ 1 .. 3 ], j -> arrow( y, y ) );;
gap> i := List( ex, e -> arrow( u, x ) );; p := List( ex, e -> arrow( x, u ) );;
gap> AddPrimitiveIdempotentsOfIdentity( C, function( cat, a )
>     if IsIdenticalObj( a, x ) then return ex; fi;
>     if IsIdenticalObj( a, y ) then return ey; fi;
>     return [ ];
> end );
gap> AddIdempotentSplittingOrFail( C, function( cat, e )
>     local j;
>     if IsIdenticalObj( e, ey[1] ) then return [ arrow( u, y ), arrow( y, u ) ]; fi;
>     if IsIdenticalObj( e, ey[2] ) then return fail; fi;
>     if IsIdenticalObj( e, ey[3] ) then Error( "continued after failure" ); fi;
>     j := PositionProperty( ex, f -> IsIdenticalObj( e, f ) );
>     return [ i[j], p[j] ];
> end );
gap> Finalize( C );;
gap> [ HasIsKrullSchmidtCategory( C ), CanCompute( C, "KrullSchmidtDecompositionOfObject" ) ];
[ false, false ]
gap> KrullSchmidtDecompositionOfObjectOrFail( C, x ) = [ i, p ];
true
gap> KrullSchmidtDecompositionOfObjectOrFail( y );
fail
gap> KrullSchmidtDecompositionOfObjectOrFail( z );
[ [ ], [ ] ]

# Dualizing the ingredients also gives the partial decomposition.
gap> D := Opposite( C : only_primitive_operations := true );;
gap> d := KrullSchmidtDecompositionOfObjectOrFail( D, Opposite( x ) );;
gap> List( d, row -> List( row, Opposite ) ) = [ p, i ];
true
gap> KrullSchmidtDecompositionOfObjectOrFail( D, Opposite( y ) );
fail

# A supplied partial decomposition must dualize without a splitting operation.
gap> B := CreateCapCategory( "chosen partial decomposition" );;
gap> AddIsEqualForObjects( B, { cat, a, b } -> IsIdenticalObj( a, b ) );
gap> AddIsCongruentForMorphisms( B, { cat, f, g } -> IsIdenticalObj( f, g ) );
gap> a := CreateCapCategoryObjectWithAttributes( B );;
gap> b := CreateCapCategoryObjectWithAttributes( B );;
gap> j := CreateCapCategoryMorphismWithAttributes( B, b, a );;
gap> q := CreateCapCategoryMorphismWithAttributes( B, a, b );;
gap> AddKrullSchmidtDecompositionOfObjectOrFail( B, function( cat, t )
>     if IsIdenticalObj( t, a ) then return [ [ j ], [ q ] ]; fi;
>     return fail;
> end );
gap> Finalize( B );;
gap> D := Opposite( B : only_primitive_operations := true );;
gap> d := KrullSchmidtDecompositionOfObjectOrFail( D, Opposite( a ) );;
gap> [ IsIdenticalObj( Opposite( d[1][1] ), q ), IsIdenticalObj( Opposite( d[2][1] ), j ),
>     KrullSchmidtDecompositionOfObjectOrFail( Opposite( b ) ) ];
[ true, true, fail ]
gap> W := WrapperCategory( B, rec( ) );;
gap> d := KrullSchmidtDecompositionOfObjectOrFail( a / W );;
gap> List( d, row -> List( row, UnderlyingCell ) ) = [ [ j ], [ q ] ];
true
gap> KrullSchmidtDecompositionOfObjectOrFail( b / W );
fail
gap> STOP_TEST( "KrullSchmidtDecompositionOfObjectOrFail", 1 );
