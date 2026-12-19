gap> START_TEST( "IdempotentCompleteCategory" );
gap> LoadPackage( "CAP", false );;

# The doctrine is self-dual and does not require addition.
gap> C := TerminalCategoryWithMultipleObjects( : FinalizeCategory := false );;
gap> SetIsIdempotentCompleteCategory( C, true );
gap> AddIdempotentSplitting( C, function( cat, e )
>     local x, y;
>     x := Source( e );
>     y := ObjectConstructor( cat, "Y" );
>     return [ ZeroMorphism( cat, y, x ), ZeroMorphism( cat, x, y ) ];
> end, 1 );
gap> Finalize( C );;
gap> D := Opposite( C );;
gap> [ IsIdempotentCompleteCategory( D ), CanCompute( D, "IdempotentSplitting" ) ];
[ true, true ]
gap> e := IdentityMorphism( "X" / C );;
gap> s := IdempotentSplitting( C, e );;
gap> t := IdempotentSplitting( D, Opposite( e ) );;
gap> List( t, Opposite ) = Reversed( s );
true
gap> ForAll( t, f -> IsIdenticalObj( CapCategory( f ), D ) );
true
gap> "IdempotentSplitting" in ListOfDefiningOperations( "IsIdempotentCompleteCategory" );
true
gap> List( [ SetIsCategoryWithEqualizers, SetIsCategoryWithCoequalizers ], function( set )
>     local D;
>     D := CreateCapCategory( "test" );
>     set( D, true );
>     return IsIdempotentCompleteCategory( D );
> end );
[ true, true ]
gap> STOP_TEST( "IdempotentCompleteCategory", 1 );
