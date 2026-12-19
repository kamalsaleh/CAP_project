# SPDX-License-Identifier: GPL-2.0-or-later
gap> START_TEST( "RepeatedSelfEnrichedWrapper" );
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> C := CategoryOfRows( HomalgFieldOfRationals( ) );;
gap> x := 1 / C;;
gap> U := WrapperCategory( C, rec( ) );; V := WrapperCategory( C, rec( ) );;
gap> check := function( W )
> local a, b, f, h, i;
> a := x / W;; b := ( 2 / C ) / W;;
> f := BasisOfExternalHom( a, b )[1];
> h := HomomorphismStructureOnObjects( a, b );
> i := InterpretMorphismAsMorphismFromDistinguishedObjectToHomomorphismStructure( f );
> return IsIdenticalObj( CapCategory( h ), W ) and IsIdenticalObj( CapCategory( i ), W ) and
> IsCongruentForMorphisms( InterpretMorphismFromDistinguishedObjectToHomomorphismStructureAsMorphism( a, b, i ), f ) and
> IsCongruentForMorphisms( HomomorphismStructureOnMorphisms( IdentityMorphism( a ), IdentityMorphism( b ) ), IdentityMorphism( h ) );
> end;;
gap> List( [ U, V ], check );
[ true, true ]
gap> STOP_TEST( "RepeatedSelfEnrichedWrapper", 1 );
