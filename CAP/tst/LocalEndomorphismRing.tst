gap> START_TEST( "LocalEndomorphismRing" );
gap> LoadPackage( "CAP", false );;

# The zero ring is not local and its zero idempotent is not primitive.
gap> T := TerminalCategoryWithMultipleObjects( );;
gap> a := "zero" / T;;
gap> [ IsLocalEndomorphismRing( T, a ), IsPrimitiveIdempotentMorphism( T, IdentityMorphism( a ) ) ];
[ false, false ]

# A semiperfect ring can have primitive idempotents without splittings.
gap> C := CreateCapCategory( "one object" );;
gap> SetIsCategoryWithSemiperfectEndomorphismRings( C, true );
gap> AddIsCongruentForMorphisms( C, { cat, f, g } -> IsIdenticalObj( f, g ) );
gap> x := CreateCapCategoryObjectWithAttributes( C );;
gap> p := CreateCapCategoryMorphismWithAttributes( C, x, x );;
gap> AddPrimitiveIdempotentsOfIdentity( C, { cat, a } -> [ p ] );
gap> Finalize( C );;
gap> [ IsLocalEndomorphismRing( x ), CanCompute( C, "IdempotentSplitting" ) ];
[ true, false ]
gap> STOP_TEST( "LocalEndomorphismRing", 1 );
