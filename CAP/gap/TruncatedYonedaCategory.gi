# SPDX-License-Identifier: GPL-2.0-or-later

InstallMethodWithCache( YonedaExtDimensions,
  [ IsObjectInTruncatedYonedaCategory, IsObjectInTruncatedYonedaCategory ],
  function( X, Y )
    local E, C, x, y, d;

    E := CapCategory( X );
    if not IsIdenticalObj( E, CapCategory( Y ) ) then
        Error( "the objects must belong to the same Yoneda category" );
    fi;
    C := UnderlyingCategory( E );
    x := UnderlyingObject( X );
    y := UnderlyingObject( Y );
    d := YonedaTruncationDegree( E );
    if d = 0 then
        return Immutable( [ Length( BasisOfExternalHom( C, x, y ) ) ] );
    fi;
    return Immutable( List( [ 0 .. d ], n -> DimensionOfExt( C, x, y, n ) ) );
end );

BindGlobal( "CAP_INTERNAL_YONEDA_ZERO", function( X, Y )
    local z;
    z := Zero( CommutativeSemiringOfLinearCategory( CapCategory( X ) ) );
    return List( YonedaExtDimensions( X, Y ), n -> ListWithIdenticalEntries( n, z ) );
end );

InstallMethod( HomogeneousYonedaMorphism,
  [ IsObjectInTruncatedYonedaCategory, IsObjectInTruncatedYonedaCategory, IsInt, IsList ],
  function( X, Y, n, row )
    local E, blocks;
    E := CapCategory( X );
    if n < 0 or n > YonedaTruncationDegree( E ) then
        Error( "degree outside the truncation" );
    fi;
    blocks := CAP_INTERNAL_YONEDA_ZERO( X, Y );
    blocks[n+1] := row;
    return MorphismConstructor( E, X, blocks, Y );
end );

InstallMethod( YonedaComponent, [ IsMorphismInTruncatedYonedaCategory, IsInt ],
  function( f, n )
    if n < 0 or n > YonedaTruncationDegree( CapCategory( f ) ) then
        Error( "degree outside the truncation" );
    fi;
    return HomogeneousYonedaMorphism( Source( f ), Range( f ), n, YonedaCoordinates( f )[n+1] );
end );

BindGlobal( "CAP_INTERNAL_YONEDA_INCLUDE", function( X, f, Y )
    local E, C, row;
    E := CapCategory( X );
    C := UnderlyingCategory( E );
    if YonedaTruncationDegree( E ) = 0 then
        row := CoefficientsOfMorphism( C, f );
    else
        row := CoefficientsOfExtension( C, UnderlyingObject( X ), UnderlyingObject( Y ), 0, [ f ] );
    fi;
    return HomogeneousYonedaMorphism( X, Y, 0, row );
end );

BindGlobal( "CAP_INTERNAL_YONEDA_CONSTANT", function( f )
    local E, C, x, y, row;
    E := CapCategory( f );
    C := UnderlyingCategory( E );
    x := UnderlyingObject( Source( f ) );
    y := UnderlyingObject( Range( f ) );
    row := YonedaCoordinates( f )[1];
    if YonedaTruncationDegree( E ) > 0 then
        return ExtensionFromCoefficients( C, x, y, 0, row )[1];
    elif IsEmpty( row ) then
        return ZeroMorphism( C, x, y );
    fi;
    return LinearCombinationOfMorphisms( C, x, row, BasisOfExternalHom( C, x, y ), y );
end );

InstallMethod( DegreeZeroYonedaEmbedding, [ IsTruncatedYonedaCategory ],
  function( E )
    local F;
    F := CapFunctor( "Degree zero embedding", UnderlyingCategory( E ), E );
    AddObjectFunction( F, x -> ObjectConstructor( E, x ) );
    AddMorphismFunction( F, CAP_INTERNAL_YONEDA_INCLUDE );
    return F;
end );

InstallMethod( DegreeZeroYonedaProjection, [ IsTruncatedYonedaCategory ],
  function( E )
    local F;
    F := CapFunctor( "Degree zero projection", E, UnderlyingCategory( E ) );
    AddObjectFunction( F, X -> UnderlyingObject( X ) );
    AddMorphismFunction( F, { x, f, y } -> CAP_INTERNAL_YONEDA_CONSTANT( f ) );
    return F;
end );

BindGlobal( "CAP_INTERNAL_YONEDA_COMPOSE", function( E, f, g )
    local C, X, Y, Z, objects, a, b, result, i, j, h;
    C := UnderlyingCategory( E );
    X := Source( f );
    Y := Range( f );
    Z := Range( g );
    if YonedaTruncationDegree( E ) = 0 then
        return CAP_INTERNAL_YONEDA_INCLUDE( X, PreCompose( C,
            CAP_INTERNAL_YONEDA_CONSTANT( f ), CAP_INTERNAL_YONEDA_CONSTANT( g ) ), Z );
    fi;
    objects := List( [ X, Y, Z ], UnderlyingObject );
    a := YonedaCoordinates( f );
    b := YonedaCoordinates( g );
    result := CAP_INTERNAL_YONEDA_ZERO( X, Z );
    for i in PositionsProperty( a, row -> not IsZero( row ) ) do
        for j in [ 1 .. Length( result ) - i + 1 ] do
            h := i + j - 1;
            if not IsEmpty( result[h] ) and not IsZero( b[j] ) then
                result[h] := result[h] + YonedaProduct( C, objects, i-1, j-1, a[i], b[j] );
            fi;
        od;
    od;
    return MorphismConstructor( E, X, result, Z );
end );

BindGlobal( "CAP_INTERNAL_YONEDA_ADDITIVE_STRUCTURE", function( E, C )
    local wrap, include;
    wrap := x -> ObjectConstructor( E, x );
    include := CAP_INTERNAL_YONEDA_INCLUDE;
    SetIsAdditiveCategory( E, true );
    if CanCompute( C, "ZeroObject" ) then
        AddZeroObject( E, E -> wrap( ZeroObject( C ) ) );
    fi;
    if CanCompute( C, "DirectSum" ) then
        E!.supports_empty_limits := IsBound( C!.supports_empty_limits ) and C!.supports_empty_limits;
        AddDirectSum( E, { E, L } -> wrap( DirectSum( C, List( L, UnderlyingObject ) ) ) );
    fi;
    if CanCompute( C, "InjectionOfCofactorOfDirectSumWithGivenDirectSum" ) then
        AddInjectionOfCofactorOfDirectSumWithGivenDirectSum( E, { E, L, i, S } ->
            include( L[i], InjectionOfCofactorOfDirectSumWithGivenDirectSum( C,
                List( L, UnderlyingObject ), i, UnderlyingObject( S ) ), S ) );
    fi;
    if CanCompute( C, "ProjectionInFactorOfDirectSumWithGivenDirectSum" ) then
        AddProjectionInFactorOfDirectSumWithGivenDirectSum( E, { E, L, i, S } ->
            include( S, ProjectionInFactorOfDirectSumWithGivenDirectSum( C,
                List( L, UnderlyingObject ), i, UnderlyingObject( S ) ), L[i] ) );
    fi;
    if CanCompute( C, "AdditiveGenerators" ) then
        AddAdditiveGenerators( E, E -> List( AdditiveGenerators( C ), wrap ) );
    fi;
    if CanCompute( C, "CertifiedAdditiveGenerators" ) then
        AddCertifiedAdditiveGenerators( E, E -> List( CertifiedAdditiveGenerators( C ), wrap ) );
    fi;
    if HasIsKrullSchmidtCategory( C ) and IsKrullSchmidtCategory( C ) then
        SetIsKrullSchmidtCategory( E, true );
    fi;
    if CanCompute( C, "IsIndecomposableObject" ) then
        AddIsIndecomposableObject( E, { E, X } -> IsIndecomposableObject( C, UnderlyingObject( X ) ) );
    fi;
    if CanCompute( C, "IndecomposableSummandsOfObject" ) then
        AddIndecomposableSummandsOfObject( E, { E, X } ->
            List( IndecomposableSummandsOfObject( C, UnderlyingObject( X ) ), wrap ) );
    fi;
end );

InstallMethod( TruncatedYonedaCategory, [ IsCapCategory, IsInt ],
  FunctionWithNamedArguments( [ [ "FinalizeCategory", true ] ],
  function( CAP_NAMED_ARGUMENTS, C, d )
    local k, E, required, zero, include, field, scalar;

    if d < 0 then
        Error( "the truncation degree must be nonnegative" );
    fi;
    required := [ "IdentityMorphism", "IsEqualForObjects" ];
    if d = 0 then
        Append( required, [ "BasisOfExternalHom", "CoefficientsOfMorphism", "LinearCombinationOfMorphisms",
            "ZeroMorphism", "PreCompose" ] );
    else
        Append( required, [ "DimensionOfExt", "CoefficientsOfExtension", "ExtensionFromCoefficients", "YonedaProduct" ] );
    fi;
    if not HasIsHomFiniteLinearCategory( C ) or not IsHomFiniteLinearCategory( C )
        or not ForAll( required, op -> CanCompute( C, op ) ) then
        Error( "expected a Hom-finite linear category with computable operations: ", required );
    fi;
    k := CommutativeSemiringOfLinearCategory( C );
    E := CreateCapCategoryWithDataTypes( Concatenation( "TruncatedYonedaCategory( ", Name( C ), ", ", String( d ), " )" ),
        IsTruncatedYonedaCategory, IsObjectInTruncatedYonedaCategory, IsMorphismInTruncatedYonedaCategory,
        IsCapCategoryTwoCell, CapJitDataTypeOfObjectOfCategory( C ),
        CapJitDataTypeOfListOf( CapJitDataTypeOfListOf( CapJitDataTypeOfElementOfRing( k ) ) ), fail );
    SetUnderlyingCategory( E, C );
    SetYonedaTruncationDegree( E, d );
    SetCommutativeSemiringOfLinearCategory( E, k );
    SetIsHomFiniteLinearCategory( E, true );
    field := CAP_INTERNAL_RADICAL_FIELD( C );
    scalar := function( x )
        if IsInt( x ) then
            return x * One( k );
        fi;
        if not SemiringElementFilter( k )( x ) or ( field <> fail and not x in field ) then
            Error( "expected coordinates over the ground field" );
        fi;
        return x;
    end;
    zero := CAP_INTERNAL_YONEDA_ZERO;
    include := CAP_INTERNAL_YONEDA_INCLUDE;
    AddObjectConstructor( E, function( E, x )
        if not IsCapCategoryObject( x ) or not IsIdenticalObj( CapCategory( x ), C ) then
            Error( "expected an object of the underlying category" );
        fi;
        return CreateCapCategoryObjectWithAttributes( E, UnderlyingObject, x );
    end );
    AddObjectDatum( E, { E, X } -> UnderlyingObject( X ) );
    AddMorphismConstructor( E, function( E, X, rows, Y )
        if not IsDenseList( rows ) or not ForAll( rows, IsDenseList )
            or List( rows, Length ) <> YonedaExtDimensions( X, Y ) then
            Error( "wrong dimensions of the homogeneous coordinate vectors" );
        fi;
        return CreateCapCategoryMorphismWithAttributes( E, X, Y, YonedaCoordinates, Immutable( List( rows, row -> List( row, scalar ) ) ) );
    end );
    AddMorphismDatum( E, { E, f } -> YonedaCoordinates( f ) );
    if CanCompute( C, "IsWellDefinedForObjects" ) then
        AddIsWellDefinedForObjects( E, { E, X } -> IsWellDefinedForObjects( C, UnderlyingObject( X ) ) );
    fi;
    AddIsWellDefinedForMorphisms( E, { E, f } ->
        List( YonedaCoordinates( f ), Length ) = YonedaExtDimensions( Source( f ), Range( f ) ) );
    AddIsEqualForObjects( E, { E, X, Y } -> IsEqualForObjects( C, UnderlyingObject( X ), UnderlyingObject( Y ) ) );
    AddIsEqualForMorphisms( E, { E, f, g } -> YonedaCoordinates( f ) = YonedaCoordinates( g ) );
    AddIsCongruentForMorphisms( E, { E, f, g } -> YonedaCoordinates( f ) = YonedaCoordinates( g ) );
    AddPreCompose( E, CAP_INTERNAL_YONEDA_COMPOSE );
    AddIdentityMorphism( E, { E, X } -> include( X, IdentityMorphism( C, UnderlyingObject( X ) ), X ) );
    AddZeroMorphism( E, { E, X, Y } -> MorphismConstructor( E, X, zero( X, Y ), Y ) );
    AddIsZeroForMorphisms( E, { E, f } -> ForAll( YonedaCoordinates( f ), IsZero ) );
    AddAdditionForMorphisms( E, { E, f, g } -> MorphismConstructor( E, Source( f ),
        ListN( YonedaCoordinates( f ), YonedaCoordinates( g ), { a, b } -> a + b ), Range( f ) ) );
    AddAdditiveInverseForMorphisms( E, { E, f } -> MorphismConstructor( E, Source( f ),
        List( YonedaCoordinates( f ), a -> -a ), Range( f ) ) );
    AddMultiplyWithElementOfCommutativeSemiringForMorphisms( E, { E, r, f } ->
        MorphismConstructor( E, Source( f ), List( YonedaCoordinates( f ), a -> r * a ), Range( f ) ) );
    AddCoefficientsOfMorphism( E, { E, f } -> Concatenation( YonedaCoordinates( f ) ) );
    AddBasisOfExternalHom( E, function( E, X, Y )
        local dims, basis;
        dims := YonedaExtDimensions( X, Y );
        basis := function( i )
            if dims[i] = 0 then
                return [];
            fi;
            return List( IdentityMat( dims[i] ), row -> HomogeneousYonedaMorphism( X, Y, i-1, One( k ) * row ) );
        end;
        return Concatenation( List( [ 1 .. d+1 ], basis ) );
    end );
    # The positive degrees form a nilpotent ideal, and the quotient is C.
    if CanCompute( C, "BasisOfRadicalOfExternalHom" ) then
        AddBasisOfRadicalOfExternalHom( E, function( E, X, Y )
            local radical, basis, n;
            radical := BasisOfRadicalOfExternalHom( C, UnderlyingObject( X ), UnderlyingObject( Y ) );
            basis := BasisOfExternalHom( E, X, Y );
            n := YonedaExtDimensions( X, Y )[1];
            return Concatenation( List( radical, f -> include( X, f, Y ) ), basis{[ n+1 .. Length( basis ) ]} );
        end );
    fi;
    if CanCompute( C, "IsIsomorphism" ) then
        AddIsIsomorphism( E, { E, f } -> IsIsomorphism( C, CAP_INTERNAL_YONEDA_CONSTANT( f ) ) );
    fi;
    if CanCompute( C, "InverseForMorphisms" ) then
        AddInverseForMorphisms( E, function( E, f )
            local g, t, inverse, i;
            g := include( Range( f ), InverseForMorphisms( C, CAP_INTERNAL_YONEDA_CONSTANT( f ) ), Source( f ) );
            # t = 1 - g f has positive degree, hence t^(d+1) = 0.
            t := IdentityMorphism( E, Range( f ) ) - PreCompose( E, g, f );
            inverse := g;
            if not IsZeroForMorphisms( E, t ) then
                for i in [ 1 .. d ] do
                    inverse := g + PreCompose( E, t, inverse );
                od;
            fi;
            return inverse;
        end );
    fi;
    if CanCompute( C, "IsZeroForObjects" ) then
        AddIsZeroForObjects( E, { E, X } -> IsZeroForObjects( C, UnderlyingObject( X ) ) );
    fi;
    if CanCompute( C, "IsIsomorphicForObjects" ) then
        AddIsIsomorphicForObjects( E, { E, X, Y } ->
            IsIsomorphicForObjects( C, UnderlyingObject( X ), UnderlyingObject( Y ) ) );
    fi;
    if HasIsAdditiveCategory( C ) and IsAdditiveCategory( C ) then
        CAP_INTERNAL_YONEDA_ADDITIVE_STRUCTURE( E, C );
    fi;
    if CAP_NAMED_ARGUMENTS.FinalizeCategory then
        Finalize( E );
    fi;
    return E;
end ) );
