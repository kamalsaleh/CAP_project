gap> START_TEST( "IdempotentSplitting" );
gap> LoadPackage( "CAP", false );;

# This category distinguishes the chosen retract from the original object.
gap> C := TerminalCategoryWithMultipleObjects( : FinalizeCategory := false );;
gap> AddIdempotentSplitting( C, function( cat, e )
>     local x, y;
>     x := Source( e );
>     y := ObjectConstructor( cat, "retract" );
>     return [ ZeroMorphism( cat, y, x ), ZeroMorphism( cat, x, y ) ];
> end, 1 );
gap> Finalize( C );;
gap> e := IdentityMorphism( "x" / C );;
gap> y := ImageObjectOfIdempotent( C, e );;
gap> IsEqualForObjects( C, y, "retract" / C );
true
gap> ImageEmbeddingOfIdempotentWithGivenImageObjectOfIdempotent( C, e, y ) = ImageEmbeddingOfIdempotent( C, e );
true
gap> CoastrictionToImageOfIdempotentWithGivenImageObjectOfIdempotent( C, e, y ) = CoastrictionToImageOfIdempotent( C, e );
true

# Each pair of primitives should suffice on its own, in both variances.
gap> probe := function( ops )
>     local D;
>     D := DummyCategory( rec(
>         name := "splitting",
>         properties := [ "IsAbCategory" ],
>         list_of_operations_to_install := Concatenation(
>             [ "IdentityMorphism", "IsCongruentForMorphisms", "SubtractionForMorphisms" ], ops ) ) );
>     return CanCompute( D, "IdempotentSplitting" );
> end;;
gap> List( [
>     [ "ImageEmbedding", "CoastrictionToImage" ],
>     [ "AstrictionToCoimage", "CoimageProjection" ],
>     [ "KernelEmbedding", "KernelLift" ],
>     [ "CokernelProjection", "CokernelColift" ],
>     [ "EmbeddingOfEqualizer", "UniversalMorphismIntoEqualizer" ],
>     [ "ProjectionOntoCoequalizer", "UniversalMorphismFromCoequalizer" ],
>     [ ] ], probe );
[ true, true, true, true, true, true, false ]
gap> STOP_TEST( "IdempotentSplitting", 1 );
