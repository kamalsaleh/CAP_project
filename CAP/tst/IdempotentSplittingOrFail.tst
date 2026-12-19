gap> START_TEST( "IdempotentSplittingOrFail" );
gap> LoadPackage( "CAP", false );;

# One endomorphism splits, the second is undecided.
gap> C := CreateCapCategory( "partial splittings" );;
gap> AddIsEqualForObjects( C, { cat, a, b } -> IsIdenticalObj( a, b ) );
gap> AddIsCongruentForMorphisms( C, { cat, f, g } -> IsIdenticalObj( f, g ) );
gap> x := CreateCapCategoryObjectWithAttributes( C );;
gap> y := CreateCapCategoryObjectWithAttributes( C );;
gap> arrow := { a, b } -> CreateCapCategoryMorphismWithAttributes( C, a, b );;
gap> e := arrow( x, x );; f := arrow( y, y );;
gap> i := arrow( y, x );; p := arrow( x, y );;
gap> AddIdempotentSplittingOrFail( C, function( cat, a )
>     if IsIdenticalObj( a, e ) then
>         return [ i, p ];
>     fi;
>     return fail;
> end );
gap> Finalize( C );;
gap> [ CanCompute( C, "IdempotentSplitting" ), HasIsIdempotentCompleteCategory( C ) ];
[ false, false ]
gap> [ IdempotentSplittingOrFail( e ) = [ i, p ], IdempotentSplittingOrFail( C, f ) ];
[ true, fail ]
gap> D := Opposite( C : only_primitive_operations := true );;
gap> s := IdempotentSplittingOrFail( D, Opposite( e ) );;
gap> [ IsIdenticalObj( Opposite( s[1] ), p ), IsIdenticalObj( Opposite( s[2] ), i ),
>     IdempotentSplittingOrFail( Opposite( f ) ) ];
[ true, true, fail ]

gap> W := WrapperCategory( C, rec( ) );;
gap> [ List( IdempotentSplittingOrFail( e / W ), UnderlyingCell ) = [ i, p ],
>     IdempotentSplittingOrFail( f / W ) ];
[ true, fail ]

# A total operation supplies the partial one with the same chosen maps.
gap> T := TerminalCategoryWithMultipleObjects( : FinalizeCategory := false );;
gap> AddIdempotentSplitting( T, { cat, a } -> [ a, a ], 1 );
gap> Finalize( T );;
gap> t := IdentityMorphism( "a" / T );;
gap> IdempotentSplittingOrFail( t ) = IdempotentSplitting( t );
true
gap> STOP_TEST( "IdempotentSplittingOrFail", 1 );
