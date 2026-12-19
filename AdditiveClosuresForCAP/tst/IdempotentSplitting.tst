gap> START_TEST( "IdempotentSplitting" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> k := HomalgFieldOfRationals( );;
gap> R := CategoryOfRows( k );;
gap> x := 2 / R;;
gap> e := MorphismConstructor( R, x, HomalgMatrix( [ [ 1, 1 ], [ 0, 0 ] ], 2, 2, k ), x );;
gap> check := function( C, f )
>     local s, y;
>     s := IdempotentSplitting( C, f );
>     y := ImageObjectOfIdempotent( C, f );
>     return IsEqualForObjects( C, Source( s[1] ), y )
>        and IsEqualForObjects( C, Range( s[2] ), y )
>        and IsCongruentForMorphisms( C, PreCompose( C, s[1], s[2] ), IdentityMorphism( C, y ) )
>        and IsCongruentForMorphisms( C, PreCompose( C, s[2], s[1] ), f );
> end;;
gap> List( [ ZeroMorphism( x, x ), e, IdentityMorphism( x ) ], f -> RankOfObject( ImageObjectOfIdempotent( R, f ) ) );
[ 0, 1, 2 ]
gap> ForAll( [ ZeroMorphism( x, x ), e, IdentityMorphism( x ) ], f -> check( R, f ) );
true
gap> check( Opposite( R ), Opposite( e ) );
true
gap> STOP_TEST( "IdempotentSplitting", 1 );
