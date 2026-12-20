# SPDX-License-Identifier: GPL-2.0-or-later
gap> LoadPackage( "AdditiveClosuresForCAP", false );;
gap> START_TEST( "ResolutionSteps" );
gap> checkSteps := function( k )
>     local C, M, N;
>     C := CategoryOfRows( k );
>     M := 2 / C;
>     N := 3 / C;
>     Assert( 0, IsZeroForObjects( SyzygyObject( M ) ) and IsZeroForObjects( CosyzygyObject( N ) ) );
>     Assert( 0, SyzygyEmbedding( M ) = ProjectiveResolutionStep( M )[1] );
>     Assert( 0, CosyzygyProjection( N ) = InjectiveResolutionStep( N )[2] );
>     Assert( 0, SyzygyEmbedding( Opposite( N ) ) = Opposite( CosyzygyProjection( N ) ) );
>     Assert( 0, List( [0..3], n -> DimensionOfExt( C, M, N, n ) ) = [6,0,0,0] );
>     Assert( 0, BasisOfExt( M, N, 0 ) = List( BasisOfExternalHom( M, N ), f -> [ f ] ) );
>     Assert( 0, BasisOfExtOne( M, N ) = [] );
>     Assert( 0, BasisOfExtByInjectives( C, M, N, 2 ) = [] );
>     Assert( 0, BasisOfExtByProjectives( C, M, N, 2 ) = [] );
> end;;
gap> checkSteps( HomalgFieldOfRationals( ) );
gap> checkSteps( HomalgRingOfIntegers( 2 ) );
gap> STOP_TEST( "ResolutionSteps", 1 );
