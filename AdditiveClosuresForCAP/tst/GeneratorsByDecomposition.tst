# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "GeneratorsByDecomposition" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> CertifiedAdditiveGenerators( C ) = [ 1 / C ];
true

# A non-skeletal test category with two simple classes. No AR operations.
gap> make := function( mode )
> local D, x, y, z, s, zero, generators;
> D := CreateCapCategory( "Test decomposition of generators" );
> SetIsKrullSchmidtCategory( D, true );
> AddIsCongruentForMorphisms( D, { cat, f, g } -> IsIdenticalObj( f, g ) );
> AddIsEqualForObjects( D, { cat, a, b } -> IsIdenticalObj( a, b ) );
> if mode <> "no comparison" then
>     AddIsIsomorphicForObjects( D, { cat, a, b } ->
>         IsIdenticalObj( a, b ) or ( IsIdenticalObj( a, x ) and IsIdenticalObj( b, z ) )
>             or ( IsIdenticalObj( a, z ) and IsIdenticalObj( b, x ) ) );
> fi;
> AddIndecomposableSummandsOfObject( D, function( cat, a )
>     if IsIdenticalObj( a, zero ) then return [ ]; fi;
>     if IsIdenticalObj( a, s ) then return [ x, y, x ]; fi;
>     return [ a ];
> end );
> if mode <> "no generators" then
>     AddAdditiveGenerators( D, cat -> generators );
> fi;
> Finalize( D );
> x := CreateCapCategoryObjectWithAttributes( D );
> y := CreateCapCategoryObjectWithAttributes( D );
> z := CreateCapCategoryObjectWithAttributes( D );
> s := CreateCapCategoryObjectWithAttributes( D );
> zero := CreateCapCategoryObjectWithAttributes( D );
> generators := [ zero, s, z, y, s ];
> if mode = "empty" then generators := [ ]; fi;
> return [ D, x, y, z ];
> end;;
gap> data := make( "redundant" );;
gap> D := data[1];;
gap> IsEqualForObjects( D, data[2], data[4] ) or not IsIsomorphicForObjects( D, data[2], data[4] );
false
gap> CertifiedAdditiveGenerators( D ) = data{[ 2, 3 ]};
true
gap> Length( AdditiveGenerators( D ) );
5
gap> CertifiedAdditiveGenerators( Opposite( D ) ) = List( data{[ 2, 3 ]}, Opposite );
true
gap> CertifiedAdditiveGenerators( make( "empty" )[1] );
[  ]
gap> CanCompute( make( "no comparison" )[1], "CertifiedAdditiveGenerators" );
false
gap> withoutGenerators := make( "no generators" )[1];;
gap> CanCompute( withoutGenerators, "AdditiveGenerators" ) or CanCompute( withoutGenerators, "CertifiedAdditiveGenerators" );
false
gap> STOP_TEST( "GeneratorsByDecomposition", 1 );
