# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "FiniteTypeGenerators" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> x := 1 / C;;
gap> calls := [ ];;
gap> make := function( total )
> local D;
> D := CreateCapCategory( "Test generator derivation" );
> AddIsCongruentForMorphisms( D, { cat, f, g } -> IsIdenticalObj( f, g ) );
> SetIsOfFiniteRepresentationType( D, true );
> AddCertifiedAdditiveGeneratorsOrFail( D, { cat, limit } -> fail );
> if total then
>     AddCertifiedAdditiveGenerators( D, function( cat )
>         Add( calls, cat );
>         return [ CreateCapCategoryObjectWithAttributes( cat ) ];
>     end );
> fi;
> Finalize( D );
> return D;
> end;;
gap> D := make( false );;
gap> CanCompute( D, "CertifiedAdditiveGenerators" ) or CanCompute( D, "AdditiveGenerators" );
false
gap> D := make( true );;
gap> CanCompute( D, "AdditiveGenerators" ) and IsEmpty( calls );
true
gap> L := AdditiveGenerators( D );;
gap> Length( L ) = 1 and IsIdenticalObj( CapCategory( L[1] ), D ) and Length( calls ) = 1 and IsIdenticalObj( calls[1], D );
true
gap> AdditiveGenerators( Opposite( D ) ) = List( L, Opposite );
true
gap> STOP_TEST( "FiniteTypeGenerators", 1 );
