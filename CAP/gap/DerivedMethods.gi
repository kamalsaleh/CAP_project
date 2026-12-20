# SPDX-License-Identifier: GPL-2.0-or-later
# CAP: Categories, Algorithms, Programming
#
# Implementations
#

###########################
##
## In a terminal category
##
###########################

AddDerivationToCAP( IsLiftable,
                    "Two morphisms with equal targets are mutually liftable in a terminal category",
                    [  ],
                    
  function( cat, morphism1, morphism2 )
        
    ## equality of targets is part of the specification of the input and checked by the pre-function
    return true;
    
end : CategoryFilter := IsTerminalCategory );

###########################
##
## In an object finite category
##
###########################

##
AddDerivationToCAP( RandomObjectByInteger,
        "RandomObjectByInteger using SetOfObjectsOfCategory",
        [ [ SetOfObjectsOfCategory, 1 ] ],

  function( cat, n ) # n will be ignored

    return Random( SetOfObjectsOfCategory( cat ) );

end : CategoryFilter := IsObjectFiniteCategory );

###########################
##
## In a finite category
##
###########################

##
AddDerivationToCAP( SetOfMorphismsOfFiniteCategory,
        "SetOfMorphismsOfFiniteCategory using SetOfObjectsOfCategory and MorphismsOfExternalHom",
        [ [ SetOfObjectsOfCategory, 1 ],
          [ MorphismsOfExternalHom, 4 ] ],
        
  function( C )
    local objs;
    
    objs := SetOfObjectsOfCategory( C );
    
    ## varying the target (column-index) before varying the source ("row"-index)
    ## in the for-loops below is enforced by SetOfMorphismsOfFiniteCategory for IsCategoryFromNerveData,
    ## which in turn is enforced by our convention for ProjectionInFactorOfDirectProduct in SkeletalFinSets,
    ## which is the "double-reverse" convention of the GAP command Cartesian:
    
    # gap> A := FinSet( 3 );
    # |3|
    # gap> B := FinSet( 4 );
    # |4|
    # gap> data := List( [ A, B ], AsList );
    # [ [ 0 .. 2 ], [ 0 .. 3 ] ]
    # gap> pi1 := ProjectionInFactorOfDirectProduct( [ A, B ], 1 );
    # |12| → |3|
    # gap> pi2 := ProjectionInFactorOfDirectProduct( [ A, B ], 2 );
    # |12| → |4|
    # gap> List( [ 0 .. 11 ], i -> [ pi1(i), pi2(i) ] );
    # [ [ 0, 0 ], [ 1, 0 ], [ 2, 0 ], [ 0, 1 ], [ 1, 1 ], [ 2, 1 ], [ 0, 2 ], [ 1, 2 ], [ 2, 2 ], [ 0, 3 ], [ 1, 3 ], [ 2, 3 ] ]
    # gap> List( Cartesian( Reversed( data ) ), Reversed );
    # [ [ 0, 0 ], [ 1, 0 ], [ 2, 0 ], [ 0, 1 ], [ 1, 1 ], [ 2, 1 ], [ 0, 2 ], [ 1, 2 ], [ 2, 2 ], [ 0, 3 ], [ 1, 3 ], [ 2, 3 ] ]
    # gap> L1 = L2;
    # true
    # gap> Cartesian( data );
    # [ [ 0, 0 ], [ 0, 1 ], [ 0, 2 ], [ 0, 3 ], [ 1, 0 ], [ 1, 1 ], [ 1, 2 ], [ 1, 3 ], [ 2, 0 ], [ 2, 1 ], [ 2, 2 ], [ 2, 3 ] ]
    # gap> L1 = L3;
    # false
    
    return Concatenation( List( objs, t ->
                   Concatenation( List( objs, s ->
                           MorphismsOfExternalHom( C, s, t ) ) ) ) );
    
end : CategoryFilter := IsFiniteCategory );

##
AddDerivationToCAP( RandomMorphismByInteger,
        "RandomMorphismByInteger using SetOfMorphismsOfFiniteCategory",
        [ [ SetOfMorphismsOfFiniteCategory, 1 ] ],

  function( cat, n )

    return Random( SetOfMorphismsOfFiniteCategory( cat ) );

end : CategoryFilter := IsFiniteCategory );

AddDerivationToCAP( RandomMorphismWithFixedSourceByInteger,
        "RandomMorphismWithFixedSourceByInteger using SetOfMorphismsOfFiniteCategory",
        [ [ SetOfMorphismsOfFiniteCategory, 1 ],
          [ IsEqualForObjects, 2 ] ],
        
  function( cat, S, n )
    
    return Random( Filtered( SetOfMorphismsOfFiniteCategory( cat ),
                      m -> IsEqualForObjects( cat, S, Source( m ) ) ) );
    
end : CategoryFilter := IsFiniteCategory );

AddDerivationToCAP( RandomMorphismWithFixedRangeByInteger,
        "RandomMorphismWithFixedRangeByInteger using SetOfMorphismsOfFiniteCategory",
        [ [ SetOfMorphismsOfFiniteCategory, 1 ],
          [ IsEqualForObjects, 2 ] ],
        
  function( cat, R, n )
    
    return Random( Filtered( SetOfMorphismsOfFiniteCategory( cat ),
                      m -> IsEqualForObjects( cat, R, Range( m ) ) ) );
    
end : CategoryFilter := IsFiniteCategory );

AddDerivationToCAP( RandomMorphismWithFixedSourceAndRangeByInteger,
        "RandomMorphismWithFixedSourceAndRangeByInteger using SetOfMorphismsOfFiniteCategory",
        [ [ SetOfMorphismsOfFiniteCategory, 1 ],
          [ IsHomSetInhabited, 1 ],
          [ IsEqualForObjects, 4 ]],
        
  function( cat, S, R, n )
    
    if not IsHomSetInhabited( cat, S, R ) then
        
      Error( "ExternalHom of given objects is not inhabited" );
        
    fi;
    
    return Random( Filtered( SetOfMorphismsOfFiniteCategory( cat ),
                      m -> IsEqualForObjects( cat, R, Range( m ) ) and
                      IsEqualForObjects( cat, S, Range( m ) )) );

end : CategoryFilter := IsFiniteCategory );

###########################
##
## Random Methods in a locally finite category with Morphisms of External Hom and Random Object
##
###########################

##
AddDerivationToCAP( RandomMorphismWithFixedSourceAndRangeByInteger,
        "RandomMorphismWithFixedSourceAndRangeByInteger and MorphismsOfExternalHom",
        [ [ MorphismsOfExternalHom, 1 ],
          [ IsHomSetInhabited, 1 ] ],
        
  function( cat, S, R, n )
    
    if not IsHomSetInhabited( cat, S, R ) then
      
      Error( "ExternalHom of given objects is not inhabited" );
      
    fi;
    
    return Random( MorphismsOfExternalHom( cat, S, R ) );
    
end : CategoryFilter := IsLocallyFiniteCategory );

##
AddDerivationToCAP( RandomMorphismWithFixedSourceByInteger,
        "RandomMorphismWithFixedSourceByInteger using RandomObjectByInteger and MorphismsOfExternalHom",
        [ [ RandomObjectByInteger, 2 ],
          [ IsHomSetInhabited, 2 ],
          [ MorphismsOfExternalHom, 1 ] ],
        
  function( cat, S, n )
    local R, i, R_temp;
      
    R := S;
      
    for i in [ 0 .. n ] do
        
      R_temp := RandomObjectByInteger( cat, n );
        
      if IsHomSetInhabited( cat, S, R_temp ) then
    
        R := R_temp;
        
        break;
          
      fi;
      
    od;
        
    return Random( MorphismsOfExternalHom( cat, S, R ) );

end : CategoryFilter := IsLocallyFiniteCategory );

##
AddDerivationToCAP( RandomMorphismWithFixedRangeByInteger,
        "RandomMorphismWithFixedRangeByInteger using RandomObjectByInteger and MorphismsOfExternalHom",
        [ [ RandomObjectByInteger, 2 ],
          [ IsHomSetInhabited, 2 ],
          [ MorphismsOfExternalHom, 1 ] ],
        
  function( cat, R, n )
    local S, i, S_temp;
    
    S := R;
    
    for i in [ 0 .. n ] do
        
      S_temp := RandomObjectByInteger( cat, n );
        
      if IsHomSetInhabited( cat, S_temp, R ) then
          
        S := S_temp;
        
        break;
        
      fi;
      
    od;
        
    return Random( MorphismsOfExternalHom( cat, S, R ) );

end : CategoryFilter := IsLocallyFiniteCategory );

##
AddDerivationToCAP( RandomMorphismByInteger,
        "RandomMorphismByInteger using RandomObjectByInteger and MorphismsOfExternalHom",
        [ [ RandomObjectByInteger, 3 ],
          [ IsHomSetInhabited, 2 ],
          [ MorphismsOfExternalHom, 1 ] ],
        
  function( cat, n )
    local S, R, i, R_temp;
      
    S := RandomObjectByInteger( cat, n );
    
    R := S;
      
    for i in [ 0 .. n ] do
      
      R_temp := RandomObjectByInteger( cat, n );
        
      if IsHomSetInhabited( cat, S, R_temp ) then
          
        R := R_temp;
        
        break;
        
      fi;
      
    od;
    
    return Random( MorphismsOfExternalHom( cat, S, R ) );

end : CategoryFilter := IsLocallyFiniteCategory );

###########################
##
## For a Category Equipped With Homomorphism Structure and RandomMorphism Methods in the Range Category
##
###########################

##
AddDerivationToCAP( RandomMorphismByInteger,
        "RandomMorphismByInteger using RandomMorphismByInteger in RangeCategoryOfHomomorphismStructure",
        [ [ RandomObjectByInteger, 3 ],
          [ DistinguishedObjectOfHomomorphismStructure, 1 ],
          [ HomomorphismStructureOnObjects, 3 ],
          [ IsHomSetInhabited, 2, RangeCategoryOfHomomorphismStructure ],
          [ RandomMorphismWithFixedSourceAndRangeByInteger, 1, RangeCategoryOfHomomorphismStructure ],
          [ InterpretMorphismFromDistinguishedObjectToHomomorphismStructureAsMorphism, 1 ],
        ],
        
  function( cat, n )
    local source, range, range_temp, range_category, distinguished_object, hom, mor, i;
    
    range_category := RangeCategoryOfHomomorphismStructure( cat );
    
    distinguished_object := DistinguishedObjectOfHomomorphismStructure( cat );
    
    source := RandomObjectByInteger( cat, n );
    
    range := source;
        
    for i in [ 0 .. n ] do
      
      range_temp := RandomObjectByInteger( cat, n );
      
      hom := HomomorphismStructureOnObjects( cat, source, range_temp );
      
      if IsHomSetInhabited( range_category, distinguished_object, hom ) then
        
        range := range_temp;
          
        break;
        
      fi;
    
    od;
    
    hom := HomomorphismStructureOnObjects( cat, source, range );
    
    mor := RandomMorphismWithFixedSourceAndRangeByInteger( range_category, distinguished_object, hom, n );
    
    return InterpretMorphismFromDistinguishedObjectToHomomorphismStructureAsMorphism( cat, source, range, mor );
    
end :
    CategoryGetters := rec( range_category := RangeCategoryOfHomomorphismStructure ),
    CategoryFilter := IsEquippedWithHomomorphismStructure );

##
AddDerivationToCAP( RandomMorphismWithFixedSourceByInteger,
        "RandomMorphismByInteger using RandomMorphismByInteger in RangeCategoryOfHomomorphismStructure",
        [ [ RandomObjectByInteger, 2 ],
          [ DistinguishedObjectOfHomomorphismStructure, 1 ],
          [ HomomorphismStructureOnObjects, 3 ],
          [ IsHomSetInhabited, 2, RangeCategoryOfHomomorphismStructure ],
          [ RandomMorphismWithFixedSourceAndRangeByInteger, 1, RangeCategoryOfHomomorphismStructure ],
          [ InterpretMorphismFromDistinguishedObjectToHomomorphismStructureAsMorphism, 1 ],
        ],
        
  function( cat, source, n )
    local range, range_temp, range_category, distinguished_object, hom, mor, i;
    
    range_category := RangeCategoryOfHomomorphismStructure( cat );
    
    distinguished_object := DistinguishedObjectOfHomomorphismStructure( cat );
    
    range := source;
        
    for i in [ 0 .. n ] do
      
      range_temp := RandomObjectByInteger( cat, n );
      
      hom := HomomorphismStructureOnObjects( cat, source, range_temp );
      
      if IsHomSetInhabited( range_category, distinguished_object, hom ) then
        
        range := range_temp;
          
        break;
        
      fi;
    
    od;
    
    hom := HomomorphismStructureOnObjects( cat, source, range );
    
    mor := RandomMorphismWithFixedSourceAndRangeByInteger( range_category, distinguished_object, hom, n );
    
    return InterpretMorphismFromDistinguishedObjectToHomomorphismStructureAsMorphism( cat, source, range, mor );
    
end :
    CategoryGetters := rec( range_category := RangeCategoryOfHomomorphismStructure ),
    CategoryFilter := IsEquippedWithHomomorphismStructure );

##
AddDerivationToCAP( RandomMorphismWithFixedRangeByInteger,
        "RandomMorphismByInteger using RandomMorphismByInteger in RangeCategoryOfHomomorphismStructure",
        [ [ RandomObjectByInteger, 2 ],
          [ DistinguishedObjectOfHomomorphismStructure, 1 ],
          [ HomomorphismStructureOnObjects, 3 ],
          [ IsHomSetInhabited, 2, RangeCategoryOfHomomorphismStructure ],
          [ RandomMorphismWithFixedSourceAndRangeByInteger, 1, RangeCategoryOfHomomorphismStructure ],
          [ InterpretMorphismFromDistinguishedObjectToHomomorphismStructureAsMorphism, 1 ],
        ],
        
  function( cat, range, n )
    local source, source_temp, range_category, distinguished_object, hom, mor, i;
    
    range_category := RangeCategoryOfHomomorphismStructure( cat );
    
    distinguished_object := DistinguishedObjectOfHomomorphismStructure( cat );
    
    source := range;
        
    for i in [ 0 .. n ] do
      
      source_temp := RandomObjectByInteger( cat, n );
      
      hom := HomomorphismStructureOnObjects( cat, source_temp, range );
      
      if IsHomSetInhabited( range_category, distinguished_object, hom ) then
        
        source := source_temp;
          
        break;
        
      fi;
    
    od;
    
    hom := HomomorphismStructureOnObjects( cat, source, range );
    
    mor := RandomMorphismWithFixedSourceAndRangeByInteger( range_category, distinguished_object, hom, n );
    
    return InterpretMorphismFromDistinguishedObjectToHomomorphismStructureAsMorphism( cat, source, range, mor );
    
end :
    CategoryGetters := rec( range_category := RangeCategoryOfHomomorphismStructure ),
    CategoryFilter := IsEquippedWithHomomorphismStructure );

##
AddDerivationToCAP( RandomMorphismWithFixedSourceAndRangeByInteger,
      "RandomMorphismWithFixedSourceAndRangeByInteger using RandomMorphismByInteger in RangeCategoryOfHomomorphismStructure",
      [ [ DistinguishedObjectOfHomomorphismStructure, 1 ],
        [ HomomorphismStructureOnObjects, 1 ],
        [ IsHomSetInhabited, 1, RangeCategoryOfHomomorphismStructure ],
        [ RandomMorphismWithFixedSourceAndRangeByInteger, 1, RangeCategoryOfHomomorphismStructure ],
        [ InterpretMorphismFromDistinguishedObjectToHomomorphismStructureAsMorphism, 1 ] ],
      
  function( cat, source, range, n )
    local range_category, distinguished_object, hom, mor;
    
    range_category := RangeCategoryOfHomomorphismStructure( cat );
    
    distinguished_object := DistinguishedObjectOfHomomorphismStructure( cat );
    
    hom := HomomorphismStructureOnObjects( cat, source, range );
    
    if not IsHomSetInhabited( range_category, distinguished_object, hom ) then
      
      Error( "ExternalHom of given objects is not inhabited" );
      
    fi;
    
    mor := RandomMorphismWithFixedSourceAndRangeByInteger( range_category, distinguished_object, hom, n );
    
    return InterpretMorphismFromDistinguishedObjectToHomomorphismStructureAsMorphism( cat, source, range, mor );
    
end :
    CategoryGetters := rec( range_category := RangeCategoryOfHomomorphismStructure ),
    CategoryFilter := IsEquippedWithHomomorphismStructure );

###########################
##
## In a finitely presented category
##
###########################

##
AddDerivationToCAP( SetOfGeneratingMorphismsOfCategory,
        "SetOfGeneratingMorphismsOfCategory for an opposite category",
        [ [ ObjectConstructor, 4 ],
          [ MorphismConstructor, 2 ],
          [ SetOfGeneratingMorphismsOfCategory, 1, OppositeCategory ] ],
        
  function( cat_op )
    local cat, morphisms;
    
    cat := OppositeCategory( cat_op );
    
    morphisms := SetOfGeneratingMorphismsOfCategory( cat );
    
    return List( morphisms, mor ->
                 MorphismConstructor( cat_op,
                         ObjectConstructor( cat_op, Target( mor ) ),
                         mor,
                         ObjectConstructor( cat_op, Source( mor ) ) ) );
    
end : CategoryGetters := rec( cat := OppositeCategory ),
      CategoryFilter := HasOppositeCategory );

###########################
##
## In a preadditive category
##
###########################

##
AddDerivationToCAP( IsHomSetInhabited,
                    "IsHomSetInhabited is always true in an Ab-category",
                    [  ],
                    
  function( cat, object1, object2 )
    
    return true;
    
end : CategoryFilter := IsAbCategory );

##
AddDerivationToCAP( IsHomSetInhabited,
                    "IsHomSetInhabited is always true in an Ab-category",
                    [  ],
                    
  function( cat, object1, object2 )
    
    return true;
    
end : CategoryFilter := IsLinearCategoryOverCommutativeSemiring );

###########################
##
## WithGiven pairs
##
###########################

AddDerivationToCAP( MorphismFromKernelObjectToSink,
                    "MorphismFromKernelObjectToSink as zero morphism from kernel object to range",
                    [ [ KernelObject, 1 ],
                      [ ZeroMorphism, 1 ] ],
                    
  function( cat, alpha )
    local K;
    
    K := KernelObject( cat, alpha );
    
    return ZeroMorphism( cat, K, Range( alpha ) );
    
  end );

##
AddDerivationToCAP( KernelLift,
                    "KernelLift using LiftAlongMonomorphism and KernelEmbedding",
                    [ [ LiftAlongMonomorphism, 1 ],
                      [ KernelEmbedding, 1 ] ],
                    
  function( cat, mor, test_object, test_morphism )
    
    return LiftAlongMonomorphism( cat, KernelEmbedding( cat, mor ), test_morphism );
    
  end );

##
AddDerivationToCAP( KernelLiftWithGivenKernelObject,
                    "KernelLift using LiftAlongMonomorphism and KernelEmbedding",
                    [ [ LiftAlongMonomorphism, 1 ],
                      [ KernelEmbeddingWithGivenKernelObject, 1 ] ],
                    
  function( cat, mor, test_object, test_morphism, kernel )
    
    return LiftAlongMonomorphism( cat, KernelEmbeddingWithGivenKernelObject( cat, mor, kernel ), test_morphism );
    
end );

##
AddDerivationToCAP( UniversalMorphismIntoDirectSum,
                    "UniversalMorphismIntoDirectSum using the injections of the direct sum",
                    [ [ PreCompose, 2 ],
                      [ InjectionOfCofactorOfDirectSum, 2 ],
                      [ SumOfMorphisms, 1 ],
                      [ DirectSum, 1 ] ],
                    
  function( cat, diagram, test_object, source )
    local nr_components;
    
    nr_components := Length( source );
    
    return SumOfMorphisms( cat,
        test_object,
        List( [ 1 .. nr_components ], i -> PreCompose( cat, source[ i ], InjectionOfCofactorOfDirectSum( cat, diagram, i ) ) ),
        DirectSum( cat, diagram )
    );
    
  end : CategoryFilter := IsAdditiveCategory );

##
AddDerivationToCAP( UniversalMorphismIntoDirectSumWithGivenDirectSum,
                    "UniversalMorphismIntoDirectSum using the injections of the direct sum",
                    [ [ PreCompose, 2 ],
                      [ InjectionOfCofactorOfDirectSumWithGivenDirectSum, 2 ],
                      [ SumOfMorphisms, 1 ] ],
                    
  function( cat, diagram, test_object, source, direct_sum )
    local nr_components;
    
    nr_components := Length( source );
  
    return SumOfMorphisms( cat,
        test_object,
        List( [ 1 .. nr_components ], i -> PreCompose( cat, source[ i ], InjectionOfCofactorOfDirectSumWithGivenDirectSum( cat, diagram, i, direct_sum ) ) ),
        direct_sum
    );
  
end : CategoryFilter := IsAdditiveCategory );

##
AddDerivationToCAP( ProjectionInFactorOfDirectSum,
                    "ProjectionInFactorOfDirectSum using UniversalMorphismFromDirectSum",
                    [ [ IdentityMorphism, 1 ],
                      [ ZeroMorphism, 2 ],
                      [ UniversalMorphismFromDirectSum, 1 ] ],
                    
  function( cat, list, projection_number )
    local id, morphisms;
    
    id := IdentityMorphism( cat, list[projection_number] );
    
    morphisms := List( [ 1 .. Length( list ) ], function( i )
        
        if i = projection_number then
            
            return id;
            
        else
            
            return ZeroMorphism( cat, list[i], list[projection_number] );
            
        fi;
        
    end );
    
    return UniversalMorphismFromDirectSum( cat, list, list[projection_number], morphisms );
    
  end );

##
AddDerivationToCAP( ProjectionInFactorOfDirectSumWithGivenDirectSum,
                    "ProjectionInFactorOfDirectSum using UniversalMorphismFromDirectSum",
                    [ [ IdentityMorphism, 1 ],
                      [ ZeroMorphism, 2 ],
                      [ UniversalMorphismFromDirectSumWithGivenDirectSum, 1 ] ],
                    
  function( cat, list, projection_number, direct_sum_object )
    local id, morphisms;
    
    id := IdentityMorphism( cat, list[projection_number] );
    
    morphisms := List( [ 1 .. Length( list ) ], function( i )
        
        if i = projection_number then
            
            return id;
            
        else
            
            return ZeroMorphism( cat, list[i], list[projection_number] );
            
        fi;
        
    end );
    
    return UniversalMorphismFromDirectSumWithGivenDirectSum( cat, list, list[projection_number], morphisms, direct_sum_object );
    
end );

##
AddDerivationToCAP( UniversalMorphismIntoTerminalObject,
                    "UniversalMorphismIntoTerminalObject computing the zero morphism",
                    [ [ TerminalObject, 1 ],
                      [ ZeroMorphism, 1 ] ],
                    
  function( cat, test_source )
    local terminal_object;
    
    terminal_object := TerminalObject( cat );
    
    return ZeroMorphism( cat, test_source, terminal_object );
    
  end : CategoryFilter := IsAdditiveCategory );

##
AddDerivationToCAP( UniversalMorphismIntoTerminalObjectWithGivenTerminalObject,
                    "UniversalMorphismIntoTerminalObject computing the zero morphism",
                    [ [ ZeroMorphism, 1 ] ],
                    
  function( cat, test_source, terminal_object )
    
    return ZeroMorphism( cat, test_source, terminal_object );
    
end : CategoryFilter := IsAdditiveCategory );

##
AddDerivationToCAP( UniversalMorphismIntoZeroObject,
                    "UniversalMorphismIntoZeroObject computing the zero morphism",
                    [ [ ZeroObject, 1 ],
                      [ ZeroMorphism, 1 ] ],
                    
  function( cat, test_source )
    local zero_object;
    
    zero_object := ZeroObject( cat );
    
    return ZeroMorphism( cat, test_source, zero_object );
    
  end : CategoryFilter := IsAdditiveCategory );

##
AddDerivationToCAP( UniversalMorphismIntoZeroObjectWithGivenZeroObject,
                    "UniversalMorphismIntoZeroObject computing the zero morphism",
                    [ [ ZeroMorphism, 1 ] ],
                    
  function( cat, test_source, zero_object )
    
    return ZeroMorphism( cat, test_source, zero_object );
    
end : CategoryFilter := IsAdditiveCategory );

## FiberProduct from DirectProduct and Equalizer

##
AddDerivationToCAP( FiberProduct,
                    "FiberProduct as the source of IsomorphismFromFiberProductToEqualizerOfDirectProductDiagram",
                    [ [ IsomorphismFromFiberProductToEqualizerOfDirectProductDiagram, 1 ] ],
                    
  function( cat, diagram )
    
    return Source( IsomorphismFromFiberProductToEqualizerOfDirectProductDiagram( cat, diagram ) );
    
end );

##
AddDerivationToCAP( ProjectionInFactorOfFiberProduct,
                    "ProjectionInFactorOfFiberProduct by composing the embedding of equalizer with the direct product projection",
                    [ [ ProjectionInFactorOfDirectProductWithGivenDirectProduct, 2 ],
                      [ PreCompose, 3 ],
                      [ EmbeddingOfEqualizer, 1 ],
                      [ DirectProduct, 1 ],
                      [ ComponentOfMorphismIntoDirectProduct, 1 ],
                      [ IsomorphismFromFiberProductToEqualizerOfDirectProductDiagram, 1 ] ],
                    
  function( cat, diagram, projection_number )
    local D, direct_product, diagram_of_equalizer, iota;
    
    D := List( diagram, Source );
    
    direct_product := DirectProduct( cat, D );
    
    diagram_of_equalizer := List( [ 1 .. Length( D ) ], i -> PreCompose( cat, ProjectionInFactorOfDirectProductWithGivenDirectProduct( cat, D, i, direct_product ), diagram[i] ) );
    
    iota := EmbeddingOfEqualizer( cat, direct_product, diagram_of_equalizer );
    
    return PreCompose( cat, IsomorphismFromFiberProductToEqualizerOfDirectProductDiagram( cat, diagram ), ComponentOfMorphismIntoDirectProduct( cat, iota, D, projection_number ) );
    
  end );

##
AddDerivationToCAP( UniversalMorphismIntoFiberProduct,
                    "UniversalMorphismIntoFiberProduct as the universal morphism into equalizer of a univeral morphism into direct product",
                    [ [ ProjectionInFactorOfDirectProductWithGivenDirectProduct, 2 ],
                      [ PreCompose, 3 ],
                      [ UniversalMorphismIntoDirectProduct, 1 ],
                      [ UniversalMorphismIntoEqualizer, 1 ],
                      [ DirectProduct, 1 ],
                      [ IsomorphismFromEqualizerOfDirectProductDiagramToFiberProduct, 1 ] ],
                    
  function( cat, diagram, test_object, tau )
    local D, direct_product, diagram_of_equalizer, chi, psi;
    
    D := List( diagram, Source );
    
    direct_product := DirectProduct( cat, D );
    
    diagram_of_equalizer := List( [ 1 .. Length( D ) ], i -> PreCompose( cat, ProjectionInFactorOfDirectProductWithGivenDirectProduct( cat, D, i, direct_product ), diagram[i] ) );
    
    chi := UniversalMorphismIntoDirectProduct( cat, D, test_object, tau );

    psi := UniversalMorphismIntoEqualizer( cat, direct_product, diagram_of_equalizer, test_object, chi );
    
    return PreCompose( cat, psi, IsomorphismFromEqualizerOfDirectProductDiagramToFiberProduct( cat, diagram ) );
    
  end );

##
AddDerivationToCAP( MorphismFromFiberProductToSink,
                    "MorphismFromFiberProductToSink by composing the first projection with the first morphism in the diagram",
                    [ [ ProjectionInFactorOfFiberProduct, 1 ],
                      [ PreCompose, 1 ] ],
                    
  function( cat, diagram )
    local pi_1;
    
    pi_1 := ProjectionInFactorOfFiberProduct( cat, diagram, 1 );
    
    return PreCompose( cat, pi_1, diagram[1] );
    
  end );

##
AddDerivationToCAP( UniversalMorphismIntoZeroObject,
                    "UniversalMorphismIntoZeroObject using UniversalMorphismIntoTerminalObject",
                    [ [ UniversalMorphismIntoTerminalObject, 1 ],
                      [ IsomorphismFromTerminalObjectToZeroObject, 1 ],
                      [ PreCompose, 1 ] ],
                    
  function( cat, obj )
    
    return PreCompose( cat, UniversalMorphismIntoTerminalObject( cat, obj ),
                       IsomorphismFromTerminalObjectToZeroObject( cat ) );
  end );

##
AddDerivationToCAP( ProjectionInFactorOfDirectSum,
                    "ProjectionInFactorOfDirectSum using ProjectionInFactorOfDirectProduct",
                    [ [ IsomorphismFromDirectSumToDirectProduct, 1 ],
                      [ ProjectionInFactorOfDirectProduct, 1 ],
                      [ PreCompose, 1 ] ],
                    
  function( cat, diagram, projection_number )
    
    return PreCompose( cat, IsomorphismFromDirectSumToDirectProduct( cat, diagram ),
                       ProjectionInFactorOfDirectProduct( cat, diagram, projection_number ) );
    
  end );

##
AddDerivationToCAP( UniversalMorphismIntoDirectSum,
                    "UniversalMorphismIntoDirectSum using UniversalMorphismIntoDirectProduct",
                    [ [ UniversalMorphismIntoDirectProduct, 1 ],
                      [ IsomorphismFromDirectProductToDirectSum, 1 ],
                      [ PreCompose, 1 ] ],
                    
  function( cat, diagram, test_object, source )
    
    return PreCompose( cat, UniversalMorphismIntoDirectProduct( cat, diagram, test_object, source ),
                       IsomorphismFromDirectProductToDirectSum( cat, diagram ) );
  end );

##
AddDerivationToCAP( ComponentOfMorphismIntoDirectSum,
                    "ComponentOfMorphismIntoDirectSum using ComponentOfMorphismIntoDirectProduct",
                    [ [ IsomorphismFromDirectSumToDirectProduct, 1 ],
                      [ ComponentOfMorphismIntoDirectProduct, 1 ],
                      [ PreCompose, 1 ] ],
                    
  function( cat, alpha, summands, nr )
    
    return ComponentOfMorphismIntoDirectProduct( cat,
        PreCompose( cat, alpha, IsomorphismFromDirectSumToDirectProduct( cat, summands ) ),
        summands,
        nr
    );
    
  end );

##
AddDerivationToCAP( UniversalMorphismIntoTerminalObject,
                    "UniversalMorphismFromInitialObject using UniversalMorphismFromZeroObject",
                    [ [ UniversalMorphismIntoZeroObject, 1 ],
                      [ IsomorphismFromZeroObjectToTerminalObject, 1 ],
                      [ PreCompose, 1 ] ],
                    
  function( cat, obj )
    
    return PreCompose( cat, UniversalMorphismIntoZeroObject( cat, obj ),
                       IsomorphismFromZeroObjectToTerminalObject( cat ) );
    
  end );

##
AddDerivationToCAP( ProjectionInFactorOfDirectProduct,
                    "ProjectionInFactorOfDirectProduct using ProjectionInFactorOfDirectSum",
                    [ [ IsomorphismFromDirectProductToDirectSum, 1 ],
                      [ ProjectionInFactorOfDirectSum, 1 ],
                      [ PreCompose, 1 ] ],
                    
  function( cat, diagram, projection_number )
    
    return PreCompose( cat, IsomorphismFromDirectProductToDirectSum( cat, diagram ),
                       ProjectionInFactorOfDirectSum( cat, diagram, projection_number ) );
  end );

##
AddDerivationToCAP( UniversalMorphismIntoDirectProduct,
                    "UniversalMorphismIntoDirectProduct using UniversalMorphismIntoDirectSum",
                    [ [ UniversalMorphismIntoDirectSum, 1 ],
                      [ IsomorphismFromDirectSumToDirectProduct, 1 ],
                      [ PreCompose, 1 ] ],
                    
  function( cat, diagram, test_object, source )
    
    return PreCompose( cat, UniversalMorphismIntoDirectSum( cat, diagram, test_object, source ),
                       IsomorphismFromDirectSumToDirectProduct( cat, diagram ) );
    
  end );

##
AddDerivationToCAP( ComponentOfMorphismIntoDirectProduct,
                    "ComponentOfMorphismIntoDirectProduct using ComponentOfMorphismIntoDirectSum",
                    [ [ IsomorphismFromDirectProductToDirectSum, 1 ],
                      [ ComponentOfMorphismIntoDirectSum, 1 ],
                      [ PreCompose, 1 ] ],
                    
  function( cat, alpha, factors, nr )
    
    return ComponentOfMorphismIntoDirectSum( cat,
        PreCompose( cat, alpha, IsomorphismFromDirectProductToDirectSum( cat, factors ) ),
        factors,
        nr
    );
    
  end );

##
AddDerivationToCAP( UniversalMorphismIntoEqualizer,
                    "UniversalMorphismIntoEqualizer using the universality of the kernel representation of the equalizer",
                    [ [ JointPairwiseDifferencesOfMorphismsIntoDirectProduct, 1 ],
                      [ KernelLift, 1 ],
                      [ IsomorphismFromKernelOfJointPairwiseDifferencesOfMorphismsIntoDirectProductToEqualizer, 1 ],
                      [ PreCompose, 1 ] ],
                    
  function( cat, A, diagram, test_object, tau )
    local joint_pairwise_differences, kernel_lift;
    
    joint_pairwise_differences := JointPairwiseDifferencesOfMorphismsIntoDirectProduct( cat, A, diagram );
    
    kernel_lift := KernelLift( cat, joint_pairwise_differences, test_object, tau );
    
    return PreCompose( cat,
             kernel_lift,
             IsomorphismFromKernelOfJointPairwiseDifferencesOfMorphismsIntoDirectProductToEqualizer( cat, A, diagram )
           );
    
  end );

##
AddDerivationToCAP( KrullSchmidtDecompositionOfObject,
                    "Split the primitive idempotents of the identity",
                    [ [ PrimitiveIdempotentsOfIdentity, 1 ],
                      [ IdempotentSplitting, 2 ] ],

  function( cat, a )
    local splittings;

    splittings := List( PrimitiveIdempotentsOfIdentity( cat, a ), e -> IdempotentSplitting( cat, e ) );

    return [ List( splittings, s -> s[1] ), List( splittings, s -> s[2] ) ];

end : CategoryFilter := IsKrullSchmidtCategory );

##
AddDerivationToCAP( KrullSchmidtDecompositionOfObjectOrFail,
                    "Use the chosen Krull-Schmidt decomposition",
                    [ [ KrullSchmidtDecompositionOfObject, 1 ] ],

  function( cat, a )

    return KrullSchmidtDecompositionOfObject( cat, a );

end );

##
AddDerivationToCAP( IsLocalEndomorphismRingOrFail,
                    "Use the total operation IsLocalEndomorphismRing",
                    [ [ IsLocalEndomorphismRing, 1 ] ],

  function( cat, a )

    return IsLocalEndomorphismRing( cat, a );

end );

##
AddDerivationToCAP( IsIndecomposableObjectOrFail,
                    "Use the total operation IsIndecomposableObject",
                    [ [ IsIndecomposableObject, 1 ] ],

  function( cat, a )

    return IsIndecomposableObject( cat, a );

end );

##
AddDerivationToCAP( PrimitiveIdempotentsOfIdentityOrFail,
                    "Use the total operation PrimitiveIdempotentsOfIdentity",
                    [ [ PrimitiveIdempotentsOfIdentity, 1 ] ],

  function( cat, a )

    return PrimitiveIdempotentsOfIdentity( cat, a );

end );

##
AddDerivationToCAP( IsIndecomposableObjectOrFail,
                    "Try to decide locality in a Krull-Schmidt category",
                    [ [ IsLocalEndomorphismRingOrFail, 1 ] ],

  function( cat, a )

    return IsLocalEndomorphismRingOrFail( cat, a );

end : CategoryFilter := IsKrullSchmidtCategory );

##
AddDerivationToCAP( KrullSchmidtDecompositionOfObjectOrFail,
                    "Try to split every primitive projector of the identity",
                    [ [ PrimitiveIdempotentsOfIdentityOrFail, 1 ],
                      [ IdempotentSplittingOrFail, 2 ] ],

  function( cat, a )
    local projectors, splittings, e, pair;

    splittings := [ ];
    projectors := PrimitiveIdempotentsOfIdentityOrFail( cat, a );
    if projectors = fail then
        return fail;
    fi;
    for e in projectors do
        pair := IdempotentSplittingOrFail( cat, e );
        if IsIdenticalObj( pair, fail ) then
            return fail;
        fi;
        Add( splittings, pair );
    od;

    return [ List( splittings, s -> s[1] ), List( splittings, s -> s[2] ) ];

end : CategoryFilter := IsAdditiveCategory and IsCategoryWithSemiperfectEndomorphismRings );

##
AddDerivationToCAP( EmbeddingsOfIndecomposableSummands,
                    "Read the embeddings from the chosen decomposition",
                    [ [ KrullSchmidtDecompositionOfObject, 1 ] ],

  function( cat, a )

    return KrullSchmidtDecompositionOfObject( cat, a )[1];

end : CategoryFilter := IsKrullSchmidtCategory );

##
AddDerivationToCAP( IndecomposableSummandsOfObject,
                    "Read the sources of the embeddings in the chosen decomposition",
                    [ [ KrullSchmidtDecompositionOfObject, 1 ] ],

  function( cat, a )

    return List( KrullSchmidtDecompositionOfObject( cat, a )[1], Source );

end : CategoryFilter := IsKrullSchmidtCategory );

##
AddDerivationToCAP( IsIndecomposableObject,
                    "Test locality of the endomorphism ring in a Krull-Schmidt category",
                    [ [ IsLocalEndomorphismRing, 1 ] ],

  function( cat, a )

    return IsLocalEndomorphismRing( cat, a );

end : CategoryFilter := IsKrullSchmidtCategory );

##
AddDerivationToCAP( IsIndecomposableObject,
                    "An indecomposable object has exactly one summand",
                    [ [ IndecomposableSummandsOfObject, 1 ] ],

  function( cat, a )

    return Length( IndecomposableSummandsOfObject( cat, a ) ) = 1;

end : CategoryFilter := IsKrullSchmidtCategory );

##
AddDerivationToCAP( PrimitiveIdempotentsOfIdentity,
                    "Compose the matching projections and embeddings of a Krull-Schmidt decomposition",
                    [ [ KrullSchmidtDecompositionOfObject, 1 ],
                      [ PreCompose, 2 ] ],

  function( cat, a )
    local d;

    d := KrullSchmidtDecompositionOfObject( cat, a );

    return List( [ 1 .. Length( d[1] ) ], j -> PreCompose( cat, d[2][j], d[1][j] ) );

end : CategoryFilter := IsKrullSchmidtCategory );

##
AddDerivationToCAP( PrimitiveIdempotentsOfIdentity,
                    "Decompose the identity as an idempotent",
                    [ [ IdentityMorphism, 1 ],
                      [ PrimitiveIdempotentDecomposition, 1 ] ],

  function( cat, a )

    return PrimitiveIdempotentDecomposition( cat, IdentityMorphism( cat, a ) );

end : CategoryFilter := IsCategoryWithSemiperfectEndomorphismRings );

##
AddDerivationToCAP( NontrivialIdempotentOfObjectOrFail,
                    "Choose a proper primitive summand of the identity",
                    [ [ PrimitiveIdempotentsOfIdentity, 1 ] ],

  function( cat, a )
    local es;

    es := PrimitiveIdempotentsOfIdentity( cat, a );
    if Length( es ) < 2 then
        return fail;
    fi;
    return es[1];

end : CategoryFilter := IsCategoryWithSemiperfectEndomorphismRings );

##
AddDerivationToCAP( IsCompleteFamilyOfOrthogonalIdempotents,
                    "Check the projectors, both orders of orthogonality and the sum",
                    [ [ IsEqualForObjects, 4 ], [ IsIdempotent, 2 ],
                      [ IsZeroForMorphisms, 10 ], [ PreCompose, 4 ], [ PostCompose, 4 ],
                      [ SumOfMorphisms, 1 ], [ IdentityMorphism, 1 ],
                      [ IsCongruentForMorphisms, 1 ] ],

  function( cat, a, es )
    local i, j, e;

    for i in [ 1 .. Length( es ) ] do
        e := es[i];
        if not IsEqualForObjects( cat, Source( e ), a ) or
           not IsEqualForObjects( cat, Range( e ), a ) or
           IsZeroForMorphisms( cat, e ) or not IsIdempotent( cat, e ) then
            return false;
        fi;
        for j in [ 1 .. i - 1 ] do
            if not IsZeroForMorphisms( cat, PreCompose( cat, e, es[j] ) ) or
               not IsZeroForMorphisms( cat, PostCompose( cat, e, es[j] ) ) then
                return false;
            fi;
        od;
    od;
    return IsCongruentForMorphisms( cat, SumOfMorphisms( cat, a, es, a ), IdentityMorphism( cat, a ) );

end : CategoryFilter := IsAbCategory );

##
AddDerivationToCAP( IsCompleteFamilyOfPrimitiveOrthogonalIdempotentsOrFail,
                    "Check orthogonality and completeness before testing each corner",
                    [ [ IsCompleteFamilyOfOrthogonalIdempotents, 1 ],
                      [ IsPrimitiveIdempotentMorphismOrFail, 2 ] ],

  function( cat, a, es )
    local result, e, primitive;

    if not IsCompleteFamilyOfOrthogonalIdempotents( cat, a, es ) then
        return false;
    fi;
    result := true;
    for e in es do
        primitive := IsPrimitiveIdempotentMorphismOrFail( cat, e );
        if primitive = false then
            return false;
        elif primitive = fail then
            result := fail;
        fi;
    od;
    return result;

end : CategoryFilter := IsAbCategory );

##
AddDerivationToCAP( IsCompleteFamilyOfPrimitiveOrthogonalIdempotents,
                    "Check primitivity after verifying a complete orthogonal family",
                    [ [ IsCompleteFamilyOfOrthogonalIdempotents, 1 ],
                      [ IsPrimitiveIdempotentMorphism, 2 ] ],

  function( cat, a, es )

    return IsCompleteFamilyOfOrthogonalIdempotents( cat, a, es ) and
           ForAll( es, e -> IsPrimitiveIdempotentMorphism( cat, e ) );

end : CategoryFilter := IsAbCategory );

##
# For d = dim End(a), the nilpotent part of f vanishes by exponent d.
# In the right regular representation g = f^n (n >= d) thus has blocks
# [u, 0] with u invertible. Every solution of g^2 b g = g has upper
# left block u^(-2), so g b g is the same projector for every solution.
# This uses neither a basis of End(a) nor a splitting of the projector.
AddDerivationToCAP( FittingIdempotent,
                    "Project onto the stable image of a power by a two-sided linear equation",
                    [ [ DimensionOfExternalHom, 1 ], [ PreCompose, 5 ],
                      [ SolveLinearSystemInAbCategory, 1 ] ],

  function( cat, f )
    local d, n, g, b;

    d := DimensionOfExternalHom( cat, Source( f ), Source( f ) );
    if d = 0 then
        return f;
    fi;
    n := 1;
    g := f;
    while n < d do
        g := PreCompose( cat, g, g );
        n := 2 * n;
    od;
    b := SolveLinearSystemInAbCategory( cat, [ [ PreCompose( cat, g, g ) ] ], [ [ g ] ], [ g ] )[1];
    return PreCompose( cat, PreCompose( cat, g, b ), g );

end : CategoryFilter := IsHomFiniteLinearCategory );

##
AddDerivationToCAP( NilpotencyIndexOfEndomorphismOrFail,
                    "Find the last nonzero power by repeated squaring and binary search",
                    [ [ DimensionOfExternalHom, 1 ], [ PreCompose, 2 ],
                      [ PostCompose, 2 ], [ IsZeroForMorphisms, 5 ] ],

  function( cat, f )
    local d, n, g, powers, j, h;

    if IsZeroForMorphisms( cat, f ) then
        return 1;
    fi;
    # A nilpotent of index r has r independent powers starting with 1.
    d := DimensionOfExternalHom( cat, Source( f ), Source( f ) );
    powers := [ ];
    n := 1;
    g := f;
    while n < d do
        h := PreCompose( cat, g, g );
        if IsZeroForMorphisms( cat, h ) then
            break;
        fi;
        Add( powers, g );
        g := h;
        n := 2 * n;
    od;
    if n >= d then
        return fail;
    fi;

    # g = f^n is nonzero and f^(2n) is zero. Append smaller powers
    # in descending order whenever the resulting product is nonzero.
    for j in Reversed( [ 1 .. Length( powers ) ] ) do
        h := PostCompose( cat, g, powers[j] );
        if not IsZeroForMorphisms( cat, h ) then
            g := h;
            n := n + 2^(j-1);
        fi;
    od;
    return n + 1;

end : CategoryFilter := IsHomFiniteLinearCategory );

##
AddDerivationToCAP( IsNilpotentEndomorphism,
                    "Test whether the nilpotency index exists",
                    [ [ NilpotencyIndexOfEndomorphismOrFail, 1 ] ],

  function( cat, f )

    return NilpotencyIndexOfEndomorphismOrFail( cat, f ) <> fail;

end );

##
AddDerivationToCAP( IsNilpotentEndomorphism,
                    "Test whether the Fitting idempotent vanishes",
                    [ [ FittingIdempotent, 1 ], [ IsZeroForMorphisms, 1 ] ],

  function( cat, f )

    return IsZeroForMorphisms( cat, FittingIdempotent( cat, f ) );

end );

##
AddDerivationToCAP( FittingDecomposition,
                    "Split the Fitting idempotent and its complement",
                    [ [ FittingIdempotent, 1 ], [ IdentityMorphism, 1 ],
                      [ SubtractionForMorphisms, 1 ], [ IdempotentSplitting, 2 ] ],

  function( cat, f )
    local e, s, t;

    e := FittingIdempotent( cat, f );
    s := IdempotentSplitting( cat, e );
    t := IdempotentSplitting( cat, SubtractionForMorphisms( cat, IdentityMorphism( cat, Source( f ) ), e ) );
    return [ [ s[1], t[1] ], [ s[2], t[2] ] ];

end );

##
AddDerivationToCAP( FittingDecompositionOrFail,
                    "Use a total Fitting decomposition",
                    [ [ FittingDecomposition, 1 ] ],

  function( cat, f )

    return FittingDecomposition( cat, f );

end );

##
AddDerivationToCAP( FittingDecompositionOrFail,
                    "Try to split both complementary Fitting projectors",
                    [ [ FittingIdempotent, 1 ], [ IdentityMorphism, 1 ],
                      [ SubtractionForMorphisms, 1 ], [ IdempotentSplittingOrFail, 2 ] ],

  function( cat, f )
    local e, s, t;

    e := FittingIdempotent( cat, f );
    s := IdempotentSplittingOrFail( cat, e );
    if s = fail then
        return fail;
    fi;
    t := IdempotentSplittingOrFail( cat, SubtractionForMorphisms( cat, IdentityMorphism( cat, Source( f ) ), e ) );
    if t = fail then
        return fail;
    fi;
    return [ [ s[1], t[1] ], [ s[2], t[2] ] ];

end );

##
AddDerivationToCAP( PrimitiveIdempotentDecomposition,
                    "Transport the primitive projectors of the retract through the splitting",
                    [ [ IdempotentSplitting, 1 ],
                      [ PrimitiveIdempotentsOfIdentity, 1 ],
                      [ PreCompose, 2 ],
                      [ PostCompose, 2 ] ],

  function( cat, e )
    local s, projectors;

    s := IdempotentSplitting( cat, e );
    projectors := PrimitiveIdempotentsOfIdentity( cat, Source( s[1] ) );

    return List( projectors, q -> PreCompose( cat, s[2], PostCompose( cat, s[1], q ) ) );

end : CategoryFilter := IsCategoryWithSemiperfectEndomorphismRings );

##
AddDerivationToCAP( IsPrimitiveIdempotentMorphismOrFail,
                    "Use the total primitivity test when available",
                    [ [ IsPrimitiveIdempotentMorphism, 1 ] ],

  function( cat, e )

    return IsPrimitiveIdempotentMorphism( cat, e );

end );

##
AddDerivationToCAP( IsPrimitiveIdempotentMorphism,
                    "An idempotent is primitive if its primitive decomposition has length one",
                    [ [ IsIdempotent, 1 ],
                      [ PrimitiveIdempotentDecomposition, 1 ] ],

  function( cat, e )

    return IsIdempotent( cat, e ) and Length( PrimitiveIdempotentDecomposition( cat, e ) ) = 1;

end : CategoryFilter := IsCategoryWithSemiperfectEndomorphismRings );

##
AddDerivationToCAP( IsLocalEndomorphismRing,
                    "A semiperfect ring is local precisely when its identity is primitive",
                    [ [ PrimitiveIdempotentsOfIdentity, 1 ] ],

  function( cat, a )

    return Length( PrimitiveIdempotentsOfIdentity( cat, a ) ) = 1;

end : CategoryFilter := IsCategoryWithSemiperfectEndomorphismRings );

##
AddDerivationToCAP( IsPrimitiveIdempotentMorphism,
                    "Test locality of the endomorphism ring of the chosen retract",
                    [ [ IsIdempotent, 1 ],
                      [ ImageObjectOfIdempotent, 1 ],
                      [ IsLocalEndomorphismRing, 1 ] ],

  function( cat, e )

    return IsIdempotent( cat, e ) and IsLocalEndomorphismRing( cat, ImageObjectOfIdempotent( cat, e ) );

end : CategoryFilter := IsCategoryWithSemiperfectEndomorphismRings );

##
AddDerivationToCAP( IdempotentSplittingOrFail,
                    "Use the chosen splitting of every idempotent",
                    [ [ IdempotentSplitting, 1 ] ],

  function( cat, e )

    return IdempotentSplitting( cat, e );

end );

##
AddDerivationToCAP( IdempotentSplitting,
                    "IdempotentSplitting by factoring an idempotent through its image",
                    [ [ ImageEmbedding, 1 ],
                      [ CoastrictionToImage, 1 ] ],

  function( cat, e )

    return [ ImageEmbedding( cat, e ), CoastrictionToImage( cat, e ) ];

end );

##
AddDerivationToCAP( IdempotentSplitting,
                    "IdempotentSplitting by taking the kernel of the complementary idempotent",
                    [ [ IdentityMorphism, 1 ],
                      [ SubtractionForMorphisms, 1 ],
                      [ KernelEmbedding, 1 ],
                      [ KernelLift, 1 ] ],

  function( cat, e )
    local x, a;

    x := Source( e );
    a := SubtractionForMorphisms( cat, IdentityMorphism( cat, x ), e );

    return [ KernelEmbedding( cat, a ), KernelLift( cat, a, x, e ) ];

end : CategoryFilter := IsAbCategory );

##
AddDerivationToCAP( IdempotentSplitting,
                    "IdempotentSplitting by equalizing an idempotent and the identity",
                    [ [ IdentityMorphism, 1 ],
                      [ EmbeddingOfEqualizer, 1 ],
                      [ UniversalMorphismIntoEqualizer, 1 ] ],

  function( cat, e )
    local x, diagram;

    x := Source( e );
    diagram := [ e, IdentityMorphism( cat, x ) ];

    return [ EmbeddingOfEqualizer( cat, x, diagram ), UniversalMorphismIntoEqualizer( cat, x, diagram, x, e ) ];

end );

##
AddDerivationToCAP( IdempotentSplitting,
                    "IdempotentSplitting from the chosen inclusion and projection",
                    [ [ ImageEmbeddingOfIdempotent, 1 ],
                      [ CoastrictionToImageOfIdempotent, 1 ] ],

  function( cat, e )

    return [ ImageEmbeddingOfIdempotent( cat, e ), CoastrictionToImageOfIdempotent( cat, e ) ];

end );

##
AddDerivationToCAP( ImageEmbeddingOfIdempotent,
                    "ImageEmbeddingOfIdempotent as the inclusion of the splitting",
                    [ [ IdempotentSplitting, 1 ] ],

  function( cat, e )

    return IdempotentSplitting( cat, e )[1];

end );

##
AddDerivationToCAP( ImageObjectOfIdempotent,
                    "ImageObjectOfIdempotent as the source of the inclusion",
                    [ [ ImageEmbeddingOfIdempotent, 1 ] ],

  function( cat, e )

    return Source( ImageEmbeddingOfIdempotent( cat, e ) );

end );

##
AddDerivationToCAP( ImageEmbedding,
                    "ImageEmbedding as the kernel embedding of the cokernel projection",
                    [ [ CokernelProjection, 1 ],
                      [ KernelEmbedding, 1 ],
                      [ IsomorphismFromImageObjectToKernelOfCokernel, 1 ],
                      [ PreCompose, 1 ] ],
                    
  function( cat, mor )
    local image_embedding;
    
    image_embedding := KernelEmbedding( cat, CokernelProjection( cat, mor ) );
    
    return PreCompose( cat, IsomorphismFromImageObjectToKernelOfCokernel( cat, mor ),
                       image_embedding );
  
  end : CategoryFilter := IsPreAbelianCategory );

##
AddDerivationToCAP( CoastrictionToImage,
                    "CoastrictionToImage using that image embedding can be seen as a kernel",
                    [ [ ImageEmbedding, 1 ],
                      [ LiftAlongMonomorphism, 1 ] ],
                    
  function( cat, morphism )
    local image_embedding;
    
    image_embedding := ImageEmbedding( cat, morphism );
    
    return LiftAlongMonomorphism( cat, image_embedding, morphism );
  
  end );

##
AddDerivationToCAP( CoastrictionToImageWithGivenImageObject,
                    "CoastrictionToImage using that image embedding can be seen as a kernel",
                    [ [ ImageEmbeddingWithGivenImageObject, 1 ],
                      [ LiftAlongMonomorphism, 1 ] ],
                    
  function( cat, morphism, image )
    local image_embedding;
    
    image_embedding := ImageEmbeddingWithGivenImageObject( cat, morphism, image );
    
    return LiftAlongMonomorphism( cat, image_embedding, morphism );
  
end );

##
AddDerivationToCAP( UniversalMorphismFromImage,
                    "UniversalMorphismFromImage using ImageEmbedding and LiftAlongMonomorphism",
                    [ [ ImageEmbedding, 1 ],
                      [ LiftAlongMonomorphism, 1 ] ],
                    
  function( cat, morphism, test_factorization )
    local image_embedding;
    
    image_embedding := ImageEmbedding( cat, morphism );
    
    return LiftAlongMonomorphism( cat, test_factorization[2], image_embedding );
    
  end );

##
AddDerivationToCAP( UniversalMorphismFromImageWithGivenImageObject,
                    "UniversalMorphismFromImageWithGivenImageObject using ImageEmbeddingWithGivenImageObject and LiftAlongMonomorphism",
                    [ [ ImageEmbeddingWithGivenImageObject, 1 ],
                      [ LiftAlongMonomorphism, 1 ] ],
                    
  function( cat, morphism, test_factorization, image )
    local image_embedding;
    
    image_embedding := ImageEmbeddingWithGivenImageObject( cat, morphism, image );
    
    return LiftAlongMonomorphism( cat, test_factorization[2], image_embedding );
    
end );

##
AddDerivationToCAP( UniversalMorphismIntoEqualizer,
                    "UniversalMorphismIntoEqualizer using LiftAlongMonomorphism and EmbeddingOfEqualizer",
                    [ [ LiftAlongMonomorphism, 1 ],
                      [ EmbeddingOfEqualizer, 1 ] ],
                    
  function( cat, A, diagram, test_object, test_morphism )
    
    return LiftAlongMonomorphism( cat, EmbeddingOfEqualizer( cat, A, diagram ), test_morphism );
    
  end );

##
AddDerivationToCAP( UniversalMorphismIntoEqualizerWithGivenEqualizer,
                    "UniversalMorphismIntoEqualizer using LiftAlongMonomorphism and EmbeddingOfEqualizer",
                    [ [ LiftAlongMonomorphism, 1 ],
                      [ EmbeddingOfEqualizerWithGivenEqualizer, 1 ] ],
                    
  function( cat, A, diagram, test_object, test_morphism, equalizer )
    
    return LiftAlongMonomorphism( cat, EmbeddingOfEqualizerWithGivenEqualizer( cat, A, diagram, equalizer ), test_morphism );
    
end );

##
AddDerivationToCAP( MorphismFromEqualizerToSink,
                    "MorphismFromEqualizerToSink by composing the embedding with the first morphism in the diagram",
                    [ [ EmbeddingOfEqualizer, 1 ],
                      [ PreCompose, 1 ] ],
                    
  function( cat, A, diagram )
    local iota;
    
    iota := EmbeddingOfEqualizer( cat, A, diagram );
    
    return PreCompose( cat, iota, diagram[1] );
    
  end );

##
AddDerivationToCAP( ImageObjectFunctorialWithGivenImageObjects,
                    "ImageObjectFunctorialWithGivenImageObjects using the universality",
                    [ [ LiftAlongMonomorphism, 1 ],
                      [ ImageEmbeddingWithGivenImageObject, 2 ],
                      [ PreCompose, 1 ] ],
                    
  function( cat, I, alpha, nu, alphap, Ip )
    
    return LiftAlongMonomorphism( cat,
                   ImageEmbeddingWithGivenImageObject( cat, alphap, Ip ),
                   PreCompose( cat, ImageEmbeddingWithGivenImageObject( cat, alpha, I ), nu ) );
    
end );

##
AddDerivationToCAP( ProjectiveCoverObject,
                    "ProjectiveCoverObject as the source of EpimorphismFromProjectiveCoverObject",
                    [ [ EpimorphismFromProjectiveCoverObject, 1 ] ],
                    
  function( cat, obj )
    
    return Source( EpimorphismFromProjectiveCoverObject( cat, obj ) );
    
end );

###########################
##
## Methods returning a boolean
##
###########################

##
AddDerivationToCAP( IsEqualForObjects,
                    "skeletality",
                    [ [ IsIsomorphicForObjects, 1 ] ],
                    
  function( cat, object_1, object_2 )
    
    return IsIsomorphicForObjects( cat, object_1, object_2 );
    
end : CategoryFilter := IsSkeletalCategory );

##
AddDerivationToCAP( IsIsomorphicForObjects,
                    "skeletality",
                    [ [ IsEqualForObjects, 1 ] ],
                    
  function( cat, object_1, object_2 )
    
    return IsEqualForObjects( cat, object_1, object_2 );
    
end : CategoryFilter := IsSkeletalCategory );

##
AddDerivationToCAP( IsBijectiveObject,
                    "IsBijectiveObject by checking if the object is both projective and injective",
                    [ [ IsProjective, 1 ],
                      [ IsInjective, 1 ] ],
                    
  function( cat, object )
    
    return IsProjective( cat, object ) and IsInjective( cat, object );
    
end );

##
AddDerivationToCAP( IsProjective,
                    "IsProjective by checking if the object is a retract of some projective object",
                    [ [ EpimorphismFromSomeProjectiveObject, 1 ],
                      [ IsSplitEpimorphism, 1 ] ],
                    
  function( cat, object )
    
    return IsSplitEpimorphism( cat, EpimorphismFromSomeProjectiveObject( cat, object ) );
    
end );

##
AddDerivationToCAP( IsOne,
                    "IsOne by comparing with the identity morphism",
                    [ [ IdentityMorphism, 1 ],
                      [ IsCongruentForMorphisms, 1 ] ],
                    
  function( cat, morphism )
    local object;
    
    object := Source( morphism );
    
    return IsCongruentForMorphisms( cat, IdentityMorphism( cat, object ), morphism );
    
end );

##
AddDerivationToCAP( IsEndomorphism,
                    "IsEndomorphism by deciding whether source and range are equal as objects",
                    [ [ IsEqualForObjects, 1 ] ],
                    
  function( cat, morphism )
    
    return IsEqualForObjects( cat, Source( morphism ), Range( morphism ) );
    
end );

##
AddDerivationToCAP( IsAutomorphism,
                    "IsAutomorphism by checking IsEndomorphism and IsIsomorphism",
                    [ [ IsEndomorphism, 1 ],
                      [ IsIsomorphism, 1 ] ],
                    
  function( cat, morphism )
    
    return IsEndomorphism( cat, morphism ) and IsIsomorphism( cat, morphism );
    
end );

##
AddDerivationToCAP( IsZeroForMorphisms,
                    "IsZeroForMorphisms by deciding whether the given morphism is congruent to the zero morphism",
                    [ [ ZeroMorphism, 1 ],
                      [ IsCongruentForMorphisms, 1 ] ],
                    
  function( cat, morphism )
    local zero_morphism;
    
    zero_morphism := ZeroMorphism( cat, Source( morphism ), Range( morphism ) );
    
    return IsCongruentForMorphisms( cat, zero_morphism, morphism );
    
end );

##
AddDerivationToCAP( IsEqualToIdentityMorphism,
                    "IsEqualToIdentityMorphism using IsEqualForMorphismsOnMor and IdentityMorphism",
                    [ [ IsEqualForMorphismsOnMor, 1 ],
                      [ IdentityMorphism, 1 ] ],
                    
  function( cat, morphism )
    
    return IsEqualForMorphismsOnMor( cat, morphism, IdentityMorphism( cat, Source( morphism ) ) );
    
end );

##
AddDerivationToCAP( IsEqualToZeroMorphism,
                    "IsEqualToZeroMorphism using IsEqualForMorphisms and ZeroMorphism",
                    [ [ IsEqualForMorphisms, 1 ],
                      [ ZeroMorphism, 1 ] ],
                    
  function( cat, morphism )
    
    return IsEqualForMorphisms( cat, morphism, ZeroMorphism( cat, Source( morphism ), Range( morphism ) ) );
    
end );

##
AddDerivationToCAP( IsZeroForObjects,
                    "IsZeroForObjects by comparing identity morphism with zero morphism",
                    [ [ IsCongruentForMorphisms, 1 ],
                      [ IdentityMorphism, 1 ],
                      [ ZeroMorphism, 1 ] ],
                    
  function( cat, object )
  
    return IsCongruentForMorphisms( cat, IdentityMorphism( cat, object ), ZeroMorphism( cat, object, object ) );
    
end );

##
AddDerivationToCAP( IsTerminal,
                    "IsTerminal using IsZeroForObjects",
                    [ [ IsZeroForObjects, 1 ] ],
                    
  function( cat, object )
    
    return IsZeroForObjects( cat, object );
    
end : CategoryFilter := IsAdditiveCategory ); #Ab-Category?

##
AddDerivationToCAP( IsTerminal,
                    "IsTerminal using IsIsomorphism( cat, UniversalMorphismIntoTerminalObject )",
                    [ [ IsIsomorphism, 1 ],
                      [ UniversalMorphismIntoTerminalObject, 1 ] ],
                    
  function( cat, object )
    
    return IsIsomorphism( cat, UniversalMorphismIntoTerminalObject( cat, object ) );
    
end );

##
AddDerivationToCAP( IsWellDefinedForMorphismsWithGivenSourceAndRange,
                    "checking that source and range coincide with the given ones and then checking well-definedness as usual",
                    [ [ IsEqualForObjects, 2 ],
                      [ IsWellDefinedForMorphisms, 1 ] ],
                    
  function( cat, source, morphism, range )
    
    # Mathematically, we would first like to check if `morphism` has the expected source and range.
    # However, `IsEqualForObjects` expects well-defined objects, so we first have to check if source and range
    # of `morphism` are well-defined. We do this via `IsWellDefinedForMorphisms`, which checks well-definedness of
    # source and range via a redirect function.
    return IsWellDefinedForMorphisms( cat, morphism ) and
           IsEqualForObjects( cat, Source( morphism ), source ) and
           IsEqualForObjects( cat, Range( morphism ), range );
    
end );

##
AddDerivationToCAP( IsEqualForMorphismsOnMor,
                    "IsEqualForMorphismsOnMor using IsEqualForMorphisms",
                    [ [ IsEqualForMorphisms, 1 ],
                      [ IsEqualForObjects, 2 ] ],
                    
  function( cat, morphism_1, morphism_2 )
    local value_1, value_2;
    
    value_1 := IsEqualForObjects( cat, Source( morphism_1 ), Source( morphism_2 ) );
    
    value_2 := IsEqualForObjects( cat, Range( morphism_1 ), Range( morphism_2 ) );
    
    if value_1 and value_2 then
        
        return IsEqualForMorphisms( cat, morphism_1, morphism_2 );
        
    else
        
        return false;
        
    fi;
    
end );

##
AddDerivationToCAP( IsIdempotent,
                    "IsIdempotent by comparing the square of the morphism with itself",
                    [ [ IsCongruentForMorphisms, 1 ],
                      [ PreCompose, 1 ] ],
                    
  function( cat, morphism )
    
    return IsCongruentForMorphisms( cat, PreCompose( cat, morphism, morphism ), morphism );
    
end );

##
AddDerivationToCAP( IsMonomorphism,
                    "IsMonomorphism by deciding if the kernel is a zero object",
                    [ [ IsZeroForObjects, 1 ],
                      [ KernelObject, 1 ] ],
                    
  function( cat, morphism )
    
    return IsZeroForObjects( cat, KernelObject( cat, morphism ) );
    
end : CategoryFilter := IsAdditiveCategory );

##
AddDerivationToCAP( IsMonomorphism,
                    "IsMonomorphism by deciding if the diagonal morphism is an isomorphism",
                    [ [ IsIsomorphism, 1 ],
                      [ IdentityMorphism, 1 ],
                      [ UniversalMorphismIntoFiberProduct, 1 ] ],
                    
  function( cat, morphism )
    local pullback_diagram, pullback_projection_1, pullback_projection_2, identity, diagonal_morphism;
      
      pullback_diagram := [ morphism, morphism ];
      
      identity := IdentityMorphism( cat, Source( morphism ) );
      
      diagonal_morphism := UniversalMorphismIntoFiberProduct( cat, pullback_diagram, Source( morphism ), [ identity, identity ] );
      
      return IsIsomorphism( cat, diagonal_morphism );
    
end );

##
AddDerivationToCAP( IsIsomorphism,
                    "IsIsomorphism by deciding if it is a mono and an epi",
                    [ [ IsMonomorphism, 1 ],
                      [ IsEpimorphism, 1 ] ],
                    
  function( cat, morphism )
    
    return IsMonomorphism( cat, morphism ) and IsEpimorphism( cat, morphism );
    
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( IsIsomorphism,
                    "IsIsomorphism by deciding if it is a split mono and a split epi",
                    [ [ IsSplitMonomorphism, 1 ],
                      [ IsSplitEpimorphism, 1 ] ],
                    
  function( cat, morphism )
    
    return IsSplitMonomorphism( cat, morphism ) and IsSplitEpimorphism( cat, morphism );
    
end );

##
AddDerivationToCAP( IsIsomorphism,
                    "IsIsomorphism by deciding if it is a split mono and an epi",
                    [ [ IsSplitMonomorphism, 1 ],
                      [ IsEpimorphism, 1 ] ],
                    
  function( cat, morphism )
    
    return IsSplitMonomorphism( cat, morphism ) and IsEpimorphism( cat, morphism );
    
end );

##
AddDerivationToCAP( IsSplitMonomorphism,
                    "IsSplitMonomorphism by using IsColiftable",
                    [ [ IsColiftable, 1 ],
                      [ IdentityMorphism, 1 ] ],
                    
  function( cat, morphism )
    
    return IsColiftable( cat, morphism, IdentityMorphism( cat, Source( morphism ) ) );
  
end );

##
AddDerivationToCAP( IsEqualAsSubobjects,
                    "IsEqualAsSubobjects(sub1, sub2) if sub1 dominates sub2 and vice versa",
                    [ [ IsDominating, 2 ] ],
                    
  function( cat, sub1, sub2 )
    
    return IsDominating( cat, sub1, sub2 ) and IsDominating( cat, sub2, sub1 );
    
end );

##
AddDerivationToCAP( IsDominating,
                    "IsDominating using IsLiftableAlongMonomorphism",
                    [ [ IsLiftableAlongMonomorphism, 1 ] ],
                    
  function( cat, sub1, sub2 )
    
    return IsLiftableAlongMonomorphism( cat, sub2, sub1 );
    
end );

##
AddDerivationToCAP( IsDominating,
                    "IsDominating using IsCodominating and duality by cokernel",
                    [ [ CokernelProjection, 2 ],
                      [ IsCodominating, 1 ] ],
                    
  function( cat, sub1, sub2 )
    local cokernel_projection_1, cokernel_projection_2;
    
    cokernel_projection_1 := CokernelProjection( cat, sub1 );
    
    cokernel_projection_2 := CokernelProjection( cat, sub2 );
    
    return IsCodominating( cat, cokernel_projection_2, cokernel_projection_1 );
    
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( IsDominating,
                    "IsDominating(sub1, sub2) by deciding if sub1 composed with CokernelProjection(cat, sub2) is zero",
                    [ [ CokernelProjection, 1 ],
                      [ PreCompose, 1 ],
                      [ IsZeroForMorphisms, 1 ] ],
                    
  function( cat, sub1, sub2 )
    local cokernel_projection, composition;
    
    cokernel_projection := CokernelProjection( cat, sub2 );
    
    composition := PreCompose( cat, sub1, cokernel_projection );
    
    return IsZeroForMorphisms( cat, composition );
    
end );

##
AddDerivationToCAP( IsLiftableAlongMonomorphism,
                    "IsLiftableAlongMonomorphism using IsLiftable",
                    [ [ IsLiftable, 1 ] ],
                    
  function( cat, iota, tau )
    
    return IsLiftable( cat, tau, iota );
    
end );

##
AddDerivationToCAP( IsProjective,
                    "",
                    [ [ EpimorphismFromProjectiveCoverObject, 1 ],
                      [ IsIsomorphism, 1 ] ],
                    
  function( cat, alpha )
    
    return IsIsomorphism( cat, EpimorphismFromProjectiveCoverObject( cat, alpha ) );
    
end );

###########################
##
## Methods returning a morphism where the source and range can directly be read of from the input
##
###########################

##
AddDerivationToCAP( SomeIsomorphismBetweenObjects,
                    "skeletality",
                    [ [ IdentityMorphism, 1 ] ],
                    
  function( cat, object_1, object_2 )
    
    return IdentityMorphism( cat, object_1 );
    
end : CategoryFilter := IsSkeletalCategory );

##
AddDerivationToCAP( ZeroMorphism,
                    "Zero morphism by composition of morphism into and from zero object",
                    [ [ PreCompose, 1 ],
                      [ UniversalMorphismIntoZeroObject, 1 ],
                      [ UniversalMorphismFromZeroObject, 1 ] ],
                    
  function( cat, obj_source, obj_range )
    
    return PreCompose( cat, UniversalMorphismIntoZeroObject( cat, obj_source ), UniversalMorphismFromZeroObject( cat, obj_range ) );
    
  end : CategoryFilter := IsAdditiveCategory );

##
AddDerivationToCAP( ZeroMorphism,
                    "computing the empty sum of morphisms",
                    [ [ SumOfMorphisms, 1 ] ],
                    
  function( cat, obj_source, obj_range )
    
    return SumOfMorphisms( cat, obj_source, [ ], obj_range );
    
  end : CategoryFilter := IsAbCategory );

##
AddDerivationToCAP( ZeroMorphism,
                    "computing the empty sum of morphisms",
                    [ [ SumOfMorphisms, 1 ] ],
                    
  function( cat, obj_source, obj_range )
    
    return SumOfMorphisms( cat, obj_source, [ ], obj_range );
    
  end : CategoryFilter := IsLinearCategoryOverCommutativeSemiring );

##
AddDerivationToCAP( PreCompose,
                    "PreCompose using PostCompose and swapping arguments",
                    [ [ PostCompose, 1 ] ],
                    
  function( cat, pre_mor, post_mor )
    
    return PostCompose( cat, post_mor, pre_mor );
    
end );

##
AddDerivationToCAP( IdentityMorphism,
                    "IdentityMorphism is the empty PreComposeList",
                    [ [ PreComposeList, 1 ] ],
                    
  function( cat, object )
    
    return PreComposeList( cat, object, CapJitTypedExpression( [ ], cat -> CapJitDataTypeOfListOf( CapJitDataTypeOfMorphismOfCategory( cat ) ) ), object );
    
end );

##
AddDerivationToCAP( PreCompose,
                    "PreCompose by wrapping the arguments in a list",
                    [ [ PreComposeList, 1 ] ],
                    
  function( cat, pre_mor, post_mor )
    
    return PreComposeList( cat, Source( pre_mor ), [ pre_mor, post_mor ], Range( post_mor ) );
    
end );

##
AddDerivationToCAP( PreComposeList,
                    "PreComposeList by iterating PreCompose",
                    [ [ IdentityMorphism, 2 ],
                      [ PreCompose, 2 ] ],
                    
  function( cat, source, morphism_list, range )
    local id_source, id_range;
    
    id_source := IdentityMorphism( cat, source );
    
    id_range := IdentityMorphism( cat, range );
    
    return Iterated( morphism_list, { alpha, beta } -> PreCompose( cat, alpha, beta ), id_source, id_range );
    
end );

##
AddDerivationToCAP( InverseForMorphisms,
                    "InverseForMorphisms using LiftAlongMonomorphism of an identity morphism",
                    [ [ IdentityMorphism, 1 ],
                      [ LiftAlongMonomorphism, 1 ] ],
                    
  function( cat, mor )
    local identity_of_range;
        
        identity_of_range := IdentityMorphism( cat, Range( mor ) );
        
        return LiftAlongMonomorphism( cat, mor, identity_of_range );
        
end );

##
AddDerivationToCAP( PreInverseForMorphisms,
                    "PreInverseForMorphisms using IdentityMorphism and Lift",
                    [ [ IdentityMorphism, 1 ],
                      [ Lift, 1 ] ],
                    
  function( cat, mor )
    
    return Lift( cat, IdentityMorphism( cat, Range( mor ) ), mor );
    
end );

##
AddDerivationToCAP( AdditionForMorphisms,
                    "AdditionForMorphisms using SumOfMorphisms",
                    [ [ SumOfMorphisms, 1 ] ],
                    
  function( cat, mor1, mor2 )
    
    return SumOfMorphisms( cat, Source( mor1 ), [ mor1, mor2 ], Range( mor1 ) );
    
end : CategoryFilter := IsAbCategory );

##
AddDerivationToCAP( AdditionForMorphisms,
                    "AdditionForMorphisms using SumOfMorphisms",
                    [ [ SumOfMorphisms, 1 ] ],
                    
  function( cat, mor1, mor2 )
    
    return SumOfMorphisms( cat, Source( mor1 ), [ mor1, mor2 ], Range( mor1 ) );
    
end : CategoryFilter := IsLinearCategoryOverCommutativeSemiring );

##
AddDerivationToCAP( AdditionForMorphisms,
                    "AdditionForMorphisms(mor1, mor2) as the composition of (mor1,mor2) with the codiagonal morphism",
                    [ [ UniversalMorphismIntoDirectSum, 1 ],
                      [ IdentityMorphism, 1 ],
                      [ UniversalMorphismFromDirectSum, 1 ],
                      [ PreCompose, 1 ] ],
                    
  function( cat, mor1, mor2 )
    local return_value, B, identity_morphism_B, componentwise_morphism, addition_morphism;
    
    B := Range( mor1 );
    
    componentwise_morphism := UniversalMorphismIntoDirectSum( cat, [ B, B ], Source( mor1 ), [ mor1, mor2 ] );
    
    identity_morphism_B := IdentityMorphism( cat, B );
    
    addition_morphism := UniversalMorphismFromDirectSum( cat, [ B, B ], B, [ identity_morphism_B, identity_morphism_B ] );
    
    return PreCompose( cat, componentwise_morphism, addition_morphism );
    
end : CategoryFilter := IsAdditiveCategory );

##
AddDerivationToCAP( SubtractionForMorphisms,
                    "SubtractionForMorphisms(mor1, mor2) as the sum of mor1 and the additive inverse of mor2",
                    [ [ AdditionForMorphisms, 1 ],
                      [ AdditiveInverseForMorphisms, 1 ] ],
                    
  function( cat, mor1, mor2 )
    
    return AdditionForMorphisms( cat, mor1, AdditiveInverseForMorphisms( cat, mor2 ) );
    
end : CategoryFilter := IsAbCategory );

##
AddDerivationToCAP( SumOfMorphisms,
                    "SumOfMorphisms using AdditionForMorphisms and ZeroMorphism",
                    [ [ AdditionForMorphisms, 2 ],
                      [ ZeroMorphism, 1 ] ],
                    
  function( cat, source, mors, target )
    local zero_morphism;
    
    zero_morphism := ZeroMorphism( cat, source, target );
    
    return Iterated( mors, { alpha, beta } -> AdditionForMorphisms( cat, alpha, beta ), zero_morphism );
    
end : CategoryFilter := IsAbCategory );

##
AddDerivationToCAP( SumOfMorphisms,
                    "SumOfMorphisms using AdditionForMorphisms and ZeroMorphism",
                    [ [ AdditionForMorphisms, 2 ],
                      [ ZeroMorphism, 1 ] ],
                    
  function( cat, source, mors, target )
    local zero_morphism;
    
    zero_morphism := ZeroMorphism( cat, source, target );
    
    return Iterated( mors, { alpha, beta } -> AdditionForMorphisms( cat, alpha, beta ), zero_morphism );
    
end : CategoryFilter := IsLinearCategoryOverCommutativeSemiring );

##
AddDerivationToCAP( SumOfMorphisms,
                    "SumOfMorphisms using LinearCombinationOfMorphisms",
                    [ [ LinearCombinationOfMorphisms, 1 ] ],
                    
  function( cat, source, mors, target )
    
    return LinearCombinationOfMorphisms( cat, source, ListWithIdenticalEntries( Length( mors ), One( CommutativeSemiringOfLinearCategory( cat ) ) ), mors, target );
    
end : CategoryFilter := cat -> HasIsLinearCategoryOverCommutativeSemiring( cat ) and IsLinearCategoryOverCommutativeSemiring( cat ) and HasCommutativeSemiringOfLinearCategory( cat ) );

##
AddDerivationToCAP( MultiplyWithElementOfCommutativeSemiringForMorphisms,
                    "MultiplyWithElementOfCommutativeSemiringForMorphisms using LinearCombinationOfMorphisms",
                    [ [ LinearCombinationOfMorphisms, 1 ] ],
                    
  function( cat, r, mor )
    
    return LinearCombinationOfMorphisms( cat, Source( mor ), [ r ], [ mor ], Target( mor ) );
    
end : CategoryFilter := cat -> HasIsLinearCategoryOverCommutativeSemiring( cat ) and IsLinearCategoryOverCommutativeSemiring( cat ) and HasCommutativeSemiringOfLinearCategory( cat ) );

##
AddDerivationToCAP( LinearCombinationOfMorphisms,
                    "LinearCombinationOfMorphisms using SumOfMorphisms and MultiplyWithElementOfCommutativeSemiringForMorphisms",
                    [ [ MultiplyWithElementOfCommutativeSemiringForMorphisms, 2 ],
                      [ SumOfMorphisms, 1 ] ],
                    
  function( cat, source, coeffs, mors, target )
    local morphisms;
    
    morphisms := ListN( coeffs, mors, { r, alpha } -> MultiplyWithElementOfCommutativeSemiringForMorphisms( cat, r, alpha ) );
    
    return SumOfMorphisms( cat, source, morphisms, target );
    
end : CategoryFilter := IsLinearCategoryOverCommutativeRing );

##
AddDerivationToCAP( LiftAlongMonomorphism,
                    "LiftAlongMonomorphism using Lift",
                    [ [ Lift, 1 ] ],
                    
  function( cat, alpha, beta )
    
    ## Caution with the order of the arguments!
    return Lift( cat, beta, alpha );
    
end );

##
AddDerivationToCAP( ProjectiveLift,
                    "ProjectiveLift using Lift",
                    [ [ Lift, 1 ] ],
                    
  function( cat, alpha, beta )
    
    return Lift( cat, alpha, beta );
    
end );

##
AddDerivationToCAP( RandomMorphismByInteger,
                    "RandomMorphismByInteger using RandomObjectByInteger and RandomMorphismWithFixedSourceByInteger",
                    [ [ RandomObjectByInteger, 1 ],
                      [ RandomMorphismWithFixedSourceByInteger, 1 ] ],
                    
  function( cat, n )
    
    return RandomMorphismWithFixedSourceByInteger( cat, RandomObjectByInteger( cat, n ), 1 + Log2Int( n ) );
    
end );

##
AddDerivationToCAP( RandomMorphismByInteger,
                    "RandomMorphismByInteger using RandomObjectByInteger and RandomMorphismWithFixedRangeByInteger",
                    [ [ RandomObjectByInteger, 1 ],
                      [ RandomMorphismWithFixedRangeByInteger, 1 ] ],
                    
  function( cat, n )
    
    return RandomMorphismWithFixedRangeByInteger( cat, RandomObjectByInteger( cat, n ),  1 + Log2Int( n ) );
    
end );

##
AddDerivationToCAP( RandomMorphismWithFixedSourceByInteger,
                    "RandomMorphismWithFixedSourceByInteger using RandomObjectByInteger and RandomMorphismWithFixedSourceAndRangeByInteger",
                    [ [ RandomObjectByInteger, 1 ],
                      [ RandomMorphismWithFixedSourceAndRangeByInteger, 1 ] ],
                    
  function( cat, S, n )
    
    return RandomMorphismWithFixedSourceAndRangeByInteger( cat, S, RandomObjectByInteger( cat, n ), 1 + Log2Int( n ) );
    
end : CategoryFilter := IsAbCategory );

##
AddDerivationToCAP( RandomMorphismWithFixedRangeByInteger,
                    "RandomMorphismWithFixedRangeByInteger using RandomObjectByInteger and RandomMorphismWithFixedSourceAndRangeByInteger",
                    [ [ RandomObjectByInteger, 1 ],
                      [ RandomMorphismWithFixedSourceAndRangeByInteger, 1 ] ],
                    
  function( cat, R, n )
    
    return RandomMorphismWithFixedSourceAndRangeByInteger( cat, RandomObjectByInteger( cat, n ), R, 1 + Log2Int( n ) );
    
end : CategoryFilter := IsAbCategory );

##
AddDerivationToCAP( RandomMorphismByInteger,
                    "RandomMorphismByInteger using RandomObjectByInteger and RandomMorphismWithFixedSourceAndRangeByInteger",
                    [ [ RandomObjectByInteger, 2 ],
                      [ RandomMorphismWithFixedSourceAndRangeByInteger, 1 ] ],
                    
  function( cat, n )
    
    return RandomMorphismWithFixedSourceAndRangeByInteger( cat, RandomObjectByInteger( cat, n ), RandomObjectByInteger( cat, n ), 1 + Log2Int( n ) );
    
end : CategoryFilter := IsAbCategory );

##
AddDerivationToCAP( RandomMorphismByList,
                    "RandomMorphismByList using RandomObjectByList and RandomMorphismWithFixedSourceByList",
                    [ [ RandomObjectByList, 1 ],
                      [ RandomMorphismWithFixedSourceByList, 1 ] ],
                    
  function( cat, L )
    
    if Length( L ) <> 2 or not ForAll( L, IsList ) then
        Error( "the list passed to 'RandomMorphismByList' in ", Name( cat ), " must be a list consisting of two lists!\n" );
    fi;
    
    return RandomMorphismWithFixedSourceByList( cat, RandomObjectByList( cat, L[1] ), L[2] );
    
end );

##
AddDerivationToCAP( RandomMorphismByList,
                    "RandomMorphismByList using RandomObjectByList and RandomMorphismWithFixedRangeByList",
                    [ [ RandomObjectByList, 1 ],
                      [ RandomMorphismWithFixedRangeByList, 1 ] ],
                    
  function( cat, L )
    
    if Length( L ) <> 2 or not ForAll( L, IsList ) then
        Error( "the list passed to 'RandomMorphismByList' in ", Name( cat ), " must be a list consisting of two lists!\n" );
    fi;
    
    return RandomMorphismWithFixedRangeByList( cat, RandomObjectByList( cat, L[1] ), L[2] );
    
end );

##
AddDerivationToCAP( RandomMorphismWithFixedSourceByList,
                    "RandomMorphismWithFixedSourceByList using RandomObjectByList and RandomMorphismWithFixedSourceAndRangeByList",
                    [ [ RandomObjectByList, 1 ],
                      [ RandomMorphismWithFixedSourceAndRangeByList, 1 ] ],
                    
  function( cat, S, L )
    
    if Length( L ) <> 2 or not ForAll( L, IsList ) then
        Error( "the list passed to 'RandomMorphismWithFixedSourceByList' in ", Name( cat ), " must be a list consisting of two lists!\n" );
    fi;
    
    return RandomMorphismWithFixedSourceAndRangeByList( cat, S, RandomObjectByList( cat, L[1] ), L[2] );
    
end : CategoryFilter := IsAbCategory );

##
AddDerivationToCAP( RandomMorphismWithFixedRangeByList,
                    "RandomMorphismWithFixedRangeByList using RandomObjectByList and RandomMorphismWithFixedSourceAndRangeByList",
                    [ [ RandomObjectByList, 1 ],
                      [ RandomMorphismWithFixedSourceAndRangeByList, 1 ] ],
                    
  function( cat, R, L )
    
    if Length( L ) <> 2 or not ForAll( L, IsList ) then
        Error( "the list passed to 'RandomMorphismWithFixedRangeByList' in ", Name( cat ), " must be a list consisting of two lists!\n" );
    fi;
    
    return RandomMorphismWithFixedSourceAndRangeByList( cat, RandomObjectByList( cat, L[1] ), R, L[2] );

end : CategoryFilter := IsAbCategory );

##
AddDerivationToCAP( RandomMorphismByList,
                    "RandomMorphismByList using RandomObjectByList and RandomMorphismWithFixedSourceAndRangeByList",
                    [ [ RandomObjectByList, 2 ],
                      [ RandomMorphismWithFixedSourceAndRangeByList, 1 ] ],
                    
  function( cat, L )
    
    if Length( L ) <> 3 or not ForAll( L, IsList ) then
        Error( "the list passed to 'RandomMorphismByList' in ", Name( cat ), " must be a list consisting of three lists!\n" );
    fi;
    
    return RandomMorphismWithFixedSourceAndRangeByList( cat, RandomObjectByList( cat, L[1] ), RandomObjectByList( cat, L[2] ), L[3] );
    
end : CategoryFilter := IsAbCategory );


##
AddDerivationToCAP( IsomorphismFromKernelOfCokernelToImageObject,
                    "IsomorphismFromKernelOfCokernelToImageObject as the inverse of IsomorphismFromImageObjectToKernelOfCokernel",
                    [ [ InverseForMorphisms, 1 ],
                      [ IsomorphismFromImageObjectToKernelOfCokernel, 1 ] ],
                    
  function( cat, morphism )
    
    return InverseForMorphisms( cat, IsomorphismFromImageObjectToKernelOfCokernel( cat, morphism ) );
    
end );

##
AddDerivationToCAP( IsomorphismFromImageObjectToKernelOfCokernel,
                    "IsomorphismFromImageObjectToKernelOfCokernel as the inverse of IsomorphismFromKernelOfCokernelToImageObject",
                    [ [ InverseForMorphisms, 1 ],
                      [ IsomorphismFromKernelOfCokernelToImageObject, 1 ] ],
                    
  function( cat, morphism )
    
    return InverseForMorphisms( cat, IsomorphismFromKernelOfCokernelToImageObject( cat, morphism ) );
    
end );

##
AddDerivationToCAP( IsomorphismFromImageObjectToKernelOfCokernel,
                    "IsomorphismFromImageObjectToKernelOfCokernel using the universal property of the image",
                    [ [ KernelEmbedding, 1 ],
                      [ CokernelProjection, 1 ],
                      [ LiftAlongMonomorphism, 1 ],
                      [ UniversalMorphismFromImage, 1 ] ],
                    
  function( cat, morphism )
    local kernel_emb, morphism_to_kernel;
    
    kernel_emb := KernelEmbedding( cat, CokernelProjection( cat, morphism ) );
    
    morphism_to_kernel := LiftAlongMonomorphism( cat, kernel_emb, morphism );
    
    return UniversalMorphismFromImage( cat, morphism, Pair( morphism_to_kernel, kernel_emb ) );
    
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( IsomorphismFromEqualizerToKernelOfJointPairwiseDifferencesOfMorphismsIntoDirectProduct,
                    "IsomorphismFromEqualizerToKernelOfJointPairwiseDifferencesOfMorphismsIntoDirectProduct using the universal property of the kernel",
                    [ [ JointPairwiseDifferencesOfMorphismsIntoDirectProduct, 1 ],
                      [ Equalizer, 1 ],
                      [ EmbeddingOfEqualizerWithGivenEqualizer, 1 ],
                      [ KernelLift, 1 ] ],
                    
  function( cat, A, diagram )
    local joint_pairwise_differences, equalizer, equalizer_embedding;
    
    joint_pairwise_differences := JointPairwiseDifferencesOfMorphismsIntoDirectProduct( cat, A, diagram );
    
    equalizer := Equalizer( cat, A, diagram );
    
    equalizer_embedding := EmbeddingOfEqualizerWithGivenEqualizer( cat, A, diagram, equalizer );
    
    return KernelLift( cat, joint_pairwise_differences, equalizer, equalizer_embedding );
    
end );

##
AddDerivationToCAP( IsomorphismFromKernelOfJointPairwiseDifferencesOfMorphismsIntoDirectProductToEqualizer,
                    "IsomorphismFromKernelOfJointPairwiseDifferencesOfMorphismsIntoDirectProductToEqualizer using the universal property of the equalizer",
                    [ [ JointPairwiseDifferencesOfMorphismsIntoDirectProduct, 1 ],
                      [ KernelObject, 1 ],
                      [ KernelEmbeddingWithGivenKernelObject, 1 ],
                      [ UniversalMorphismIntoEqualizer, 1 ] ],
                    
  function( cat, A, diagram )
    local joint_pairwise_differences, kernel_object, kernel_embedding;
    
    joint_pairwise_differences := JointPairwiseDifferencesOfMorphismsIntoDirectProduct( cat, A, diagram );
    
    kernel_object := KernelObject( cat, joint_pairwise_differences );
    
    kernel_embedding := KernelEmbeddingWithGivenKernelObject( cat, joint_pairwise_differences, kernel_object );
    
    return UniversalMorphismIntoEqualizer( cat, A, diagram, kernel_object, kernel_embedding );
    
end );

##
AddDerivationToCAP( IsomorphismFromFiberProductToEqualizerOfDirectProductDiagram,
                    "IsomorphismFromFiberProductToEqualizerOfDirectProductDiagram using the universal property of the equalizer",
                    [ [ DirectProduct, 1 ],
                      [ PreCompose, 2 ],
                      [ ProjectionInFactorOfDirectProductWithGivenDirectProduct, 2 ],
                      [ ProjectionInFactorOfFiberProductWithGivenFiberProduct, 2 ],
                      [ UniversalMorphismIntoDirectProductWithGivenDirectProduct, 1 ],
                      [ FiberProduct, 1 ],
                      [ UniversalMorphismIntoEqualizer, 1 ] ],
                    
  function( cat, diagram )
    local sources_of_diagram, direct_product, direct_product_diagram, fiber_product, test_source, fiber_product_embedding;
    
    sources_of_diagram := List( diagram, Source );
    
    direct_product := DirectProduct( cat, sources_of_diagram );
    
    direct_product_diagram := List( [ 1.. Length( sources_of_diagram ) ],
                                    i -> PreCompose( cat, ProjectionInFactorOfDirectProductWithGivenDirectProduct( cat, sources_of_diagram, i, direct_product ), diagram[ i ] ) );
    
    fiber_product := FiberProduct( cat, diagram );
    
    test_source := List( [ 1 .. Length( diagram ) ], i -> ProjectionInFactorOfFiberProductWithGivenFiberProduct( cat, diagram, i, fiber_product ) );
    
    fiber_product_embedding := UniversalMorphismIntoDirectProductWithGivenDirectProduct( cat, sources_of_diagram, fiber_product, test_source, direct_product );
    
    return UniversalMorphismIntoEqualizer( cat, direct_product, direct_product_diagram, fiber_product, fiber_product_embedding );
    
end );

##
AddDerivationToCAP( IsomorphismFromFiberProductToEqualizerOfDirectProductDiagram,
                    "IsomorphismFromFiberProductToEqualizerOfDirectProductDiagram as the inverse of IsomorphismFromEqualizerOfDirectProductDiagramToFiberProduct",
                    [ [ IsomorphismFromEqualizerOfDirectProductDiagramToFiberProduct, 1 ],
                      [ InverseForMorphisms, 1 ] ],
                    
  function( cat, diagram )
    
    return InverseForMorphisms( cat, IsomorphismFromEqualizerOfDirectProductDiagramToFiberProduct( cat, diagram ) );
    
end );

##
AddDerivationToCAP( IsomorphismFromEqualizerOfDirectProductDiagramToFiberProduct,
                    "IsomorphismFromEqualizerOfDirectProductDiagramToFiberProduct using the universal property of the fiber product",
                    [ [ PreCompose, 4 ],
                      [ ProjectionInFactorOfDirectProductWithGivenDirectProduct, 2 ],
                      [ DirectProduct, 1 ],
                      [ Equalizer, 1 ],
                      [ EmbeddingOfEqualizerWithGivenEqualizer, 1 ],
                      [ UniversalMorphismIntoFiberProduct, 1 ] ],
                    
  function( cat, diagram )
    local sources_of_diagram, direct_product, direct_product_diagram, equalizer, equalizer_embedding, equalizer_of_direct_product_diagram;
    
    sources_of_diagram := List( diagram, Source );
    
    direct_product := DirectProduct( cat, sources_of_diagram );
    
    direct_product_diagram := List( [ 1.. Length( sources_of_diagram ) ],
                                    i -> PreCompose( cat, ProjectionInFactorOfDirectProductWithGivenDirectProduct( cat, sources_of_diagram, i, direct_product ), diagram[ i ] ) );
    
    equalizer := Equalizer( cat, direct_product, direct_product_diagram );
    
    equalizer_embedding := EmbeddingOfEqualizerWithGivenEqualizer( cat, direct_product, direct_product_diagram, equalizer );
    
    equalizer_of_direct_product_diagram := List( [ 1 .. Length( direct_product_diagram ) ], i -> PreCompose( cat, equalizer_embedding, direct_product_diagram[ i ] ) );
    
    return UniversalMorphismIntoFiberProduct( cat, diagram, equalizer, equalizer_of_direct_product_diagram );
    
end );

##
AddDerivationToCAP( IsomorphismFromEqualizerOfDirectProductDiagramToFiberProduct,
                    "IsomorphismFromEqualizerOfDirectProductDiagramToFiberProduct as the inverse of IsomorphismFromFiberProductToEqualizerOfDirectProductDiagram",
                    [ [ IsomorphismFromFiberProductToEqualizerOfDirectProductDiagram, 1 ],
                      [ InverseForMorphisms, 1 ] ],
                    
  function( cat, diagram )
    
    return InverseForMorphisms( cat, IsomorphismFromFiberProductToEqualizerOfDirectProductDiagram( cat, diagram ) );
    
end );

##
AddDerivationToCAP( LiftAlongMonomorphism,
                    "LiftAlongMonomorphism by inverting the kernel lift from the source to the kernel of the cokernel of a given monomorphism",
                    [ [ CokernelProjection, 1 ],
                      [ KernelLift, 2 ],
                      [ PreCompose, 1 ],
                      [ InverseForMorphisms, 1 ] ],
                    
  function( cat, monomorphism, test_morphism )
    local cokernel_proj, kernel_lift_from_source_of_monomorphism, kernel_lift_from_source_of_test_morphism;
    
    cokernel_proj := CokernelProjection( cat, monomorphism );
    
    kernel_lift_from_source_of_monomorphism :=
      KernelLift( cat, cokernel_proj, Source( monomorphism ), monomorphism );
      
    kernel_lift_from_source_of_test_morphism :=
      KernelLift( cat, cokernel_proj, Source( test_morphism ), test_morphism );
    
    return PreCompose( cat, kernel_lift_from_source_of_test_morphism, InverseForMorphisms( cat, kernel_lift_from_source_of_monomorphism ) );
    
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( ComponentOfMorphismIntoDirectProduct,
                    "ComponentOfMorphismIntoDirectProduct by composing with the direct product projection",
                    [ [ ProjectionInFactorOfDirectProduct, 1 ],
                      [ PreCompose, 1 ] ],
                    
  function( cat, alpha, factors, nr )
    
    return PreCompose( cat, alpha, ProjectionInFactorOfDirectProduct( cat, factors, nr ) );
    
end );

##
AddDerivationToCAP( ComponentOfMorphismIntoDirectSum,
                    "ComponentOfMorphismIntoDirectSum by composing with the direct sum projection",
                    [ [ ProjectionInFactorOfDirectSum, 1 ],
                      [ PreCompose, 1 ] ],
                    
  function( cat, alpha, summands, nr )
    
    return PreCompose( cat, alpha, ProjectionInFactorOfDirectSum( cat, summands, nr ) );
    
end );

##
AddDerivationToCAP( MorphismBetweenDirectSumsWithGivenDirectSums,
                    "MorphismBetweenDirectSumsWithGivenDirectSums using universal morphisms of direct sums (without support for empty limits)",
                    [ [ ZeroMorphism, 1 ],
                      [ UniversalMorphismIntoDirectSumWithGivenDirectSum, 2 ],
                      [ UniversalMorphismFromDirectSumWithGivenDirectSum, 1 ] ],
                    
  function( cat, S, diagram_S, morphism_matrix, diagram_T, T )
    local test_diagram_product, test_diagram_coproduct;
    
    if morphism_matrix = [ ] or morphism_matrix[1] = [ ] then
        return ZeroMorphism( cat, S, T );
    fi;
    
    test_diagram_coproduct := ListN( diagram_S, morphism_matrix,
        { source, row } -> UniversalMorphismIntoDirectSumWithGivenDirectSum( cat, diagram_T, source, row, T )
    );
    
    return UniversalMorphismFromDirectSumWithGivenDirectSum( cat, diagram_S, T, test_diagram_coproduct, S );
    
end : CategoryFilter := cat -> not ( IsBound( cat!.supports_empty_limits ) and cat!.supports_empty_limits = true ) );

##
AddDerivationToCAP( MorphismBetweenDirectSumsWithGivenDirectSums,
                    "MorphismBetweenDirectSumsWithGivenDirectSums using universal morphisms of direct sums (with support for empty limits)",
                    [ [ UniversalMorphismIntoDirectSumWithGivenDirectSum, 2 ],
                      [ UniversalMorphismFromDirectSumWithGivenDirectSum, 1 ] ],
                    
  function( cat, S, diagram_S, morphism_matrix, diagram_T, T )
    local test_diagram_product, test_diagram_coproduct;
    
    test_diagram_coproduct := ListN( diagram_S, morphism_matrix,
        { source, row } -> UniversalMorphismIntoDirectSumWithGivenDirectSum( cat, diagram_T, source, row, T )
    );
    
    return UniversalMorphismFromDirectSumWithGivenDirectSum( cat, diagram_S, T, test_diagram_coproduct, S );
    
end : CategoryFilter := cat -> IsBound( cat!.supports_empty_limits ) and cat!.supports_empty_limits = true );

##
AddDerivationToCAP( HomologyObjectFunctorialWithGivenHomologyObjects,
                    "HomologyObjectFunctorialWithGivenHomologyObjects using functoriality of (co)kernels and images in abelian categories",
                    [ [ ImageEmbedding, 2 ],
                      [ PreCompose, 3 ],
                      [ KernelEmbedding, 2 ],
                      [ CokernelProjection, 2 ],
                      [ CokernelObjectFunctorial, 1 ],
                      [ LiftAlongMonomorphism, 1 ],
                      [ PreComposeList, 1 ],
                      [ IsomorphismFromHomologyObjectToItsConstructionAsAnImageObject, 1 ],
                      [ IsomorphismFromItsConstructionAsAnImageObjectToHomologyObject, 1 ] ],
                    
  function( cat, homology_source, mor_list, homology_range )
    local alpha, beta, epsilon, gamma, delta, image_emb_source, image_emb_range, cok_functorial, functorial_mor;
    
    alpha := mor_list[1];
    
    beta := mor_list[2];
    
    epsilon := mor_list[3];
    
    gamma := mor_list[4];
    
    delta := mor_list[5];
    
    image_emb_source := ImageEmbedding( cat,
      PreCompose( cat, KernelEmbedding( cat, beta ), CokernelProjection( cat, alpha ) )
    );
    
    image_emb_range := ImageEmbedding( cat,
      PreCompose( cat, KernelEmbedding( cat, delta ), CokernelProjection( cat, gamma ) )
    );
    
    cok_functorial := CokernelObjectFunctorial( cat, alpha, epsilon, gamma );
    
    functorial_mor :=
      LiftAlongMonomorphism( cat,
        image_emb_range, PreCompose( cat, image_emb_source, cok_functorial )
      );
    
    return PreComposeList( cat,
        homology_source,
        [
            IsomorphismFromHomologyObjectToItsConstructionAsAnImageObject( cat, alpha, beta ),
            functorial_mor,
            IsomorphismFromItsConstructionAsAnImageObjectToHomologyObject( cat, gamma, delta ),
        ],
        homology_range
    );
    
end : CategoryFilter := IsAbelianCategory );


###########################
##
## Methods returning a morphism with source or range constructed within the method!
## If there is a method available which only constructs this source or range,
## one has to be sure that this source is equal to that construction (by IsEqualForObjects)
##
###########################

##
AddDerivationToCAP( ZeroObjectFunctorial,
                    "ZeroObjectFunctorial using ZeroMorphism",
                    [ [ ZeroObject, 1 ],
                      [ ZeroMorphism, 1 ] ],
                    
  function( cat )
    local zero_object;
    
    zero_object := ZeroObject( cat );
    
    return ZeroMorphism( cat, zero_object, zero_object );
    
end );

##
AddDerivationToCAP( JointPairwiseDifferencesOfMorphismsIntoDirectProduct,
                    "JointPairwiseDifferencesOfMorphismsIntoDirectProduct using the operations defining this morphism (without support for empty limits)",
                    [ [ UniversalMorphismIntoTerminalObject, 1 ],
                      [ UniversalMorphismIntoDirectProduct, 2 ],
                      [ SubtractionForMorphisms, 1 ] ],
                    
  function( cat, A, diagram )
    local number_of_morphisms, ranges, mor1, mor2;
    
    number_of_morphisms := Length( diagram );
    
    if number_of_morphisms = 1 then
        
        return UniversalMorphismIntoTerminalObject( cat, A );
        
    fi;
    
    ranges := List( diagram, Range );
    
    mor1 := UniversalMorphismIntoDirectProduct( cat, ranges{[ 1 .. number_of_morphisms - 1 ]}, A, diagram{[ 1 .. number_of_morphisms - 1 ]} );
    
    mor2 := UniversalMorphismIntoDirectProduct( cat, ranges{[ 2 .. number_of_morphisms ]}, A, diagram{[ 2 .. number_of_morphisms ]} );
    
    return SubtractionForMorphisms( cat, mor1, mor2 );
    
end : CategoryFilter := cat -> not ( IsBound( cat!.supports_empty_limits ) and cat!.supports_empty_limits = true ) );

##
AddDerivationToCAP( JointPairwiseDifferencesOfMorphismsIntoDirectProduct,
                    "JointPairwiseDifferencesOfMorphismsIntoDirectProduct using the operations defining this morphism (with support for empty limits)",
                    [ [ UniversalMorphismIntoDirectProduct, 2 ],
                      [ SubtractionForMorphisms, 1 ] ],
                    
  function( cat, A, diagram )
    local number_of_morphisms, ranges, mor1, mor2;
    
    number_of_morphisms := Length( diagram );
    
    ranges := List( diagram, Range );
    
    mor1 := UniversalMorphismIntoDirectProduct( cat, ranges{[ 1 .. number_of_morphisms - 1 ]}, A, diagram{[ 1 .. number_of_morphisms - 1 ]} );
    
    mor2 := UniversalMorphismIntoDirectProduct( cat, ranges{[ 2 .. number_of_morphisms ]}, A, diagram{[ 2 .. number_of_morphisms ]} );
    
    return SubtractionForMorphisms( cat, mor1, mor2 );
    
end : CategoryFilter := cat -> IsBound( cat!.supports_empty_limits ) and cat!.supports_empty_limits = true );

##
AddDerivationToCAP( JointPairwiseDifferencesOfMorphismsFromCoproduct,
                    "JointPairwiseDifferencesOfMorphismsFromCoproduct using the operations defining this morphism (without support for empty limits)",
                    [ [ UniversalMorphismFromInitialObject, 1 ],
                      [ UniversalMorphismFromCoproduct, 2 ],
                      [ SubtractionForMorphisms, 1 ] ],
                    
  function( cat, A, diagram )
    local number_of_morphisms, sources, mor1, mor2;
    
    number_of_morphisms := Length( diagram );
 
    if number_of_morphisms = 1 then
        
        return UniversalMorphismFromInitialObject( cat, A );
        
    fi;
    
    sources := List( diagram, Source );
    
    mor1 := UniversalMorphismFromCoproduct( cat, sources{[ 1 .. number_of_morphisms - 1 ]}, A, diagram{[ 1 .. number_of_morphisms - 1 ]} );
    
    mor2 := UniversalMorphismFromCoproduct( cat, sources{[ 2 .. number_of_morphisms ]}, A, diagram{[ 2 .. number_of_morphisms ]} );
    
    return SubtractionForMorphisms( cat, mor1, mor2 );
    
end : CategoryFilter := cat -> not ( IsBound( cat!.supports_empty_limits ) and cat!.supports_empty_limits = true ) );

##
AddDerivationToCAP( JointPairwiseDifferencesOfMorphismsFromCoproduct,
                    "JointPairwiseDifferencesOfMorphismsFromCoproduct using the operations defining this morphism (with support for empty limits)",
                    [ [ UniversalMorphismFromCoproduct, 2 ],
                      [ SubtractionForMorphisms, 1 ] ],
                    
  function( cat, A, diagram )
    local number_of_morphisms, sources, mor1, mor2;
    
    number_of_morphisms := Length( diagram );
    
    sources := List( diagram, Source );
    
    mor1 := UniversalMorphismFromCoproduct( cat, sources{[ 1 .. number_of_morphisms - 1 ]}, A, diagram{[ 1 .. number_of_morphisms - 1 ]} );
    
    mor2 := UniversalMorphismFromCoproduct( cat, sources{[ 2 .. number_of_morphisms ]}, A, diagram{[ 2 .. number_of_morphisms ]} );
    
    return SubtractionForMorphisms( cat, mor1, mor2 );
    
end : CategoryFilter := cat -> IsBound( cat!.supports_empty_limits ) and cat!.supports_empty_limits = true );

##
AddDerivationToCAP( EmbeddingOfEqualizer,
                    "EmbeddingOfEqualizer using the kernel embedding of JointPairwiseDifferencesOfMorphismsIntoDirectProduct",
                    [ [ KernelEmbedding, 1 ],
                      [ JointPairwiseDifferencesOfMorphismsIntoDirectProduct, 1 ],
                      [ PreCompose, 1 ],
                      [ IsomorphismFromEqualizerToKernelOfJointPairwiseDifferencesOfMorphismsIntoDirectProduct, 1 ] ],
                    
  function( cat, A, diagram )
    local kernel_of_pairwise_differences;
    
    kernel_of_pairwise_differences := KernelEmbedding( cat, JointPairwiseDifferencesOfMorphismsIntoDirectProduct( cat, A, diagram ) );
    
    return PreCompose( cat, IsomorphismFromEqualizerToKernelOfJointPairwiseDifferencesOfMorphismsIntoDirectProduct( cat, A, diagram ),
                       kernel_of_pairwise_differences );
    
end );

##
AddDerivationToCAP( IsomorphismFromZeroObjectToTerminalObject,
                    "IsomorphismFromZeroObjectToTerminalObject as the unique morphism from zero object to terminal object",
                    [ [ UniversalMorphismIntoTerminalObject, 1 ],
                      [ ZeroObject, 1 ] ],
                    
  function( cat )
    
    return UniversalMorphismIntoTerminalObject( cat, ZeroObject( cat ) );
    
end : CategoryFilter := IsAdditiveCategory );

##
AddDerivationToCAP( IsomorphismFromZeroObjectToTerminalObject,
                    "IsomorphismFromZeroObjectToTerminalObject using the universal property of the zero object",
                    [ [ UniversalMorphismFromZeroObject, 1 ],
                      [ TerminalObject, 1 ] ],
                    
  function( cat )
    
    return UniversalMorphismFromZeroObject( cat, TerminalObject( cat ) );
    
end );

##
AddDerivationToCAP( IsomorphismFromTerminalObjectToZeroObject,
                    "IsomorphismFromTerminalObjectToZeroObject as the inverse of IsomorphismFromZeroObjectToTerminalObject",
                    [ [ InverseForMorphisms, 1 ],
                      [ IsomorphismFromZeroObjectToTerminalObject, 1 ] ],
                    
  function( cat )
    
    return InverseForMorphisms( cat, IsomorphismFromZeroObjectToTerminalObject( cat ) );
    
end );

##
AddDerivationToCAP( IsomorphismFromTerminalObjectToZeroObject,
                    "IsomorphismFromTerminalObjectToZeroObject using the universal property of the zero object",
                    [ [ UniversalMorphismIntoZeroObject, 1 ],
                      [ TerminalObject, 1 ] ],
                    
  function( cat )
    
    return UniversalMorphismIntoZeroObject( cat, TerminalObject( cat ) );
    
end );

##
AddDerivationToCAP( IsomorphismFromZeroObjectToTerminalObject,
                    "IsomorphismFromZeroObjectToTerminalObject as the inverse of IsomorphismFromTerminalObjectToZeroObject",
                    [ [ InverseForMorphisms, 1 ],
                      [ IsomorphismFromTerminalObjectToZeroObject, 1 ] ],
                    
  function( cat )
    
    return InverseForMorphisms( cat, IsomorphismFromTerminalObjectToZeroObject( cat ) );
    
end );


##
AddDerivationToCAP( IsomorphismFromDirectProductToDirectSum,
                    "IsomorphismFromDirectProductToDirectSum using direct product projections and universal property of direct sum",
                    [ [ ProjectionInFactorOfDirectProduct, 2 ],
                      [ DirectProduct, 1 ],
                      [ UniversalMorphismIntoDirectSum, 1 ] ],
                    
  function( cat, diagram )
    local source;
    
    source := List( [ 1 .. Length( diagram ) ], i -> ProjectionInFactorOfDirectProduct( cat, diagram, i ) );
    
    return UniversalMorphismIntoDirectSum( cat, diagram, DirectProduct( cat, diagram ), source );
    
end );

##
AddDerivationToCAP( IsomorphismFromDirectProductToDirectSum,
                    "IsomorphismFromDirectProductToDirectSum as the inverse of IsomorphismFromDirectSumToDirectProduct",
                    [ [ IsomorphismFromDirectSumToDirectProduct, 1 ],
                      [ InverseForMorphisms, 1 ] ],
                    
  function( cat, diagram )
    
    return InverseForMorphisms( cat, IsomorphismFromDirectSumToDirectProduct( cat, diagram ) );
    
end );

##
AddDerivationToCAP( IsomorphismFromDirectSumToDirectProduct,
                    "IsomorphismFromDirectSumToDirectProduct using direct sum projections and universal property of direct product",
                    [ [ ProjectionInFactorOfDirectSum, 2 ],
                      [ DirectSum, 1 ],
                      [ UniversalMorphismIntoDirectProduct, 1 ] ],
                    
  function( cat, diagram )
    local source;
    
    source := List( [ 1 .. Length( diagram ) ], i -> ProjectionInFactorOfDirectSum( cat, diagram, i ) );
    
    return UniversalMorphismIntoDirectProduct( cat, diagram, DirectSum( cat, diagram ), source );
    
end );

##
AddDerivationToCAP( IsomorphismFromDirectSumToDirectProduct,
                    "IsomorphismFromDirectSumToDirectProduct as the inverse of IsomorphismFromDirectProductToDirectSum",
                    [ [ InverseForMorphisms, 1 ],
                      [ IsomorphismFromDirectProductToDirectSum, 1 ] ],
                    
  function( cat, diagram )
    
    return InverseForMorphisms( cat, IsomorphismFromDirectProductToDirectSum( cat, diagram ) );
    
end );

## B -β→ C ←α- A, ℓ•β = α ⇔ ν(ℓ)•H(A,β) = ν(α)
##
AddDerivationToCAP( Lift,
                    "Derive Lift using the homomorphism structure and Lift in the range of the homomorphism structure",
                    [ [ IdentityMorphism, 1 ],
                      [ InterpretMorphismAsMorphismFromDistinguishedObjectToHomomorphismStructure, 1 ],
                      [ HomomorphismStructureOnMorphisms, 1 ],
                      [ InterpretMorphismFromDistinguishedObjectToHomomorphismStructureAsMorphism, 1 ],
                      [ Lift, 1, RangeCategoryOfHomomorphismStructure ] ],
                    
  function( cat, alpha, beta )
    local range_cat, a, b;
    
    range_cat := RangeCategoryOfHomomorphismStructure( cat );
    
    a := InterpretMorphismAsMorphismFromDistinguishedObjectToHomomorphismStructure( cat, alpha );
    
    b := HomomorphismStructureOnMorphisms( cat, IdentityMorphism( cat, Source( alpha ) ), beta );
    
    return InterpretMorphismFromDistinguishedObjectToHomomorphismStructureAsMorphism( cat, Source( alpha ), Source( beta ), Lift( range_cat, a, b ) );
    
end : CategoryGetters := rec( range_cat := RangeCategoryOfHomomorphismStructure ),
      CategoryFilter := HasRangeCategoryOfHomomorphismStructure );

##
AddDerivationToCAP( IsLiftable,
                    "Derive IsLiftable using the homomorphism structure and Liftable in the range of the homomorphism structure",
                    [ [ IdentityMorphism, 1 ],
                      [ InterpretMorphismAsMorphismFromDistinguishedObjectToHomomorphismStructure, 1 ],
                      [ HomomorphismStructureOnMorphisms, 1 ],
                      [ IsLiftable, 1, RangeCategoryOfHomomorphismStructure ] ],
                    
  function( cat, alpha, beta )
    local range_cat, a, b;
    
    range_cat := RangeCategoryOfHomomorphismStructure( cat );
    
    a := InterpretMorphismAsMorphismFromDistinguishedObjectToHomomorphismStructure( cat, alpha );
    
    b := HomomorphismStructureOnMorphisms( cat, IdentityMorphism( cat, Source( alpha ) ), beta );
    
    return IsLiftable( range_cat, a, b );
    
end : CategoryGetters := rec( range_cat := RangeCategoryOfHomomorphismStructure ),
      CategoryFilter := HasRangeCategoryOfHomomorphismStructure );

## B ←β- C -α→ A, α•ℓ = β ⇔ ν(ℓ)•H(α,B) = ν(β)
##
AddDerivationToCAP( Colift,
                    "Derive Colift using the homomorphism structure and Lift in the range of the homomorphism structure",
                    [ [ IdentityMorphism, 1 ],
                      [ InterpretMorphismAsMorphismFromDistinguishedObjectToHomomorphismStructure, 1 ],
                      [ HomomorphismStructureOnMorphisms, 1 ],
                      [ InterpretMorphismFromDistinguishedObjectToHomomorphismStructureAsMorphism, 1 ],
                      [ Lift, 1, RangeCategoryOfHomomorphismStructure ] ],
                    
  function( cat, alpha, beta )
    local range_cat, b, a;
    
    range_cat := RangeCategoryOfHomomorphismStructure( cat );
    
    b := InterpretMorphismAsMorphismFromDistinguishedObjectToHomomorphismStructure( cat, beta );
    
    a := HomomorphismStructureOnMorphisms( cat, alpha, IdentityMorphism( cat, Range( beta ) ) );
    
    return InterpretMorphismFromDistinguishedObjectToHomomorphismStructureAsMorphism( cat, Range( alpha ), Range( beta ), Lift( range_cat, b, a ) );
    
end : CategoryGetters := rec( range_cat := RangeCategoryOfHomomorphismStructure ),
      CategoryFilter := HasRangeCategoryOfHomomorphismStructure );

##
AddDerivationToCAP( IsColiftable,
                    "Derive IsColiftable using the homomorphism structure and IsLiftable in the range of the homomorphism structure",
                    [ [ IdentityMorphism, 1 ],
                      [ InterpretMorphismAsMorphismFromDistinguishedObjectToHomomorphismStructure, 1 ],
                      [ HomomorphismStructureOnMorphisms, 1 ],
                      [ IsLiftable, 1, RangeCategoryOfHomomorphismStructure ] ],
                    
  function( cat, alpha, beta )
    local range_cat, b, a;
    
    range_cat := RangeCategoryOfHomomorphismStructure( cat );
    
    b := InterpretMorphismAsMorphismFromDistinguishedObjectToHomomorphismStructure( cat, beta );
    
    a := HomomorphismStructureOnMorphisms( cat, alpha, IdentityMorphism( cat, Range( beta ) ) );
    
    return IsLiftable( range_cat, b, a );
    
end : CategoryGetters := rec( range_cat := RangeCategoryOfHomomorphismStructure ),
      CategoryFilter := HasRangeCategoryOfHomomorphismStructure );

##
AddDerivationToCAP( Lift,
                    "Lift by SolveLinearSystemInAbCategory",
                    [ [ IdentityMorphism, 1 ],
                      [ SolveLinearSystemInAbCategory, 1 ] ],
                    
  function( cat, alpha, beta )
    local left_coefficients, right_coefficients, right_side, right_divide;
    
    left_coefficients := [ [ IdentityMorphism( cat, Source( alpha ) ) ] ];
    
    right_coefficients := [ [ beta ] ];
    
    right_side := [ alpha ];
    
    right_divide := SolveLinearSystemInAbCategory( cat,
                      left_coefficients, right_coefficients, right_side );
    
    return right_divide[1];
    
end );

##
AddDerivationToCAP( IsLiftable,
                    "IsLiftable by MereExistenceOfSolutionOfLinearSystemInAbCategory",
                    [ [ IdentityMorphism, 1 ],
                      [ MereExistenceOfSolutionOfLinearSystemInAbCategory, 1 ] ],
                    
  function( cat, alpha, beta )
    local left_coefficients, right_coefficients, right_side;
    
    left_coefficients := [ [ IdentityMorphism( cat, Source( alpha ) ) ] ];
    
    right_coefficients := [ [ beta ] ];
    
    right_side := [ alpha ];
    
    return MereExistenceOfSolutionOfLinearSystemInAbCategory( cat,
                      left_coefficients, right_coefficients, right_side );
    
end );

##
AddDerivationToCAP( Colift,
                    "Colift by SolveLinearSystemInAbCategory",
                    [ [ IdentityMorphism, 1 ],
                      [ SolveLinearSystemInAbCategory, 1 ] ],
                    
  function( cat, alpha, beta )
    local left_coefficients, right_coefficients, right_side, left_divide;
    
    left_coefficients := [ [ alpha ] ];
    
    right_coefficients := [ [ IdentityMorphism( cat, Range( beta ) ) ] ];
    
    right_side := [ beta ];
    
    left_divide := SolveLinearSystemInAbCategory( cat,
                      left_coefficients, right_coefficients, right_side );
    
    return left_divide[1];
    
end );

##
AddDerivationToCAP( IsColiftable,
                    "IsColiftable by MereExistenceOfSolutionOfLinearSystemInAbCategory",
                    [ [ IdentityMorphism, 1 ],
                      [ MereExistenceOfSolutionOfLinearSystemInAbCategory, 1 ] ],
                    
  function( cat, alpha, beta )
    local left_coefficients, right_coefficients, right_side;
    
    left_coefficients := [ [ alpha ] ];
    
    right_coefficients := [ [ IdentityMorphism( cat, Range( beta ) ) ] ];
    
    right_side := [ beta ];
    
    return MereExistenceOfSolutionOfLinearSystemInAbCategory( cat,
                      left_coefficients, right_coefficients, right_side );
    
end );

##
AddDerivationToCAP( IsomorphismFromItsConstructionAsAnImageObjectToHomologyObject,
                    "IsomorphismFromItsConstructionAsAnImageObjectToHomologyObject as the inverse of IsomorphismFromHomologyObjectToItsConstructionAsAnImageObject",
                    [ [ InverseForMorphisms, 1 ],
                      [ IsomorphismFromHomologyObjectToItsConstructionAsAnImageObject, 1 ] ],
                    
  function( cat, alpha, beta )
    
    return InverseForMorphisms( cat, IsomorphismFromHomologyObjectToItsConstructionAsAnImageObject( cat, alpha, beta ) );
    
end );

###########################
##
## Methods returning a nonnegative integer or infinity
##
###########################

##
AddDerivationToCAP( ProjectiveResolutionStep,
    "Form a short exact sequence using EpimorphismFromProjectiveCoverObject",
    [ [ EpimorphismFromProjectiveCoverObject, 1 ],
      [ KernelEmbedding, 1 ] ],
  function( cat, M )
    local f;

    f := EpimorphismFromProjectiveCoverObject( cat, M );
    return [ KernelEmbedding( cat, f ), f ];
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( ProjectiveResolutionStep,
    "Form a short exact sequence using EpimorphismFromSomeProjectiveObject",
    [ [ EpimorphismFromSomeProjectiveObject, 1 ],
      [ KernelEmbedding, 1 ] ],
  function( cat, M )
    local f;

    f := EpimorphismFromSomeProjectiveObject( cat, M );
    return [ KernelEmbedding( cat, f ), f ];
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( SyzygyEmbedding,
    "Extract the boundary map of a resolution step",
    [ [ ProjectiveResolutionStep, 1 ] ],
  function( cat, M )
    return ProjectiveResolutionStep( cat, M )[1];
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( SyzygyObject,
    "Take the boundary object of a resolution step",
    [ [ SyzygyEmbedding, 1 ] ],
  function( cat, M )
    return Source( SyzygyEmbedding( cat, M ) );
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( BasisOfExtByProjectives,
    "Shift along the projective resolution and quotient by the preceding coboundaries",
    [ [ BasisOfExternalHom, 3 ],
      [ SyzygyEmbedding, 2 ],
      [ IsZeroForObjects, 2 ],
      [ PreCompose, 2 ],
      [ BasisOfComplementOfSubspaceOfExternalHom, 1 ] ],
  function( cat, M, N, n )
    local i, u, restrictions;

    if n = 0 then
        return BasisOfExternalHom( cat, M, N );
    fi;
    for i in [ 1 .. n ] do
        u := SyzygyEmbedding( cat, M );
        M := Source( u );
        if IsZeroForObjects( cat, M ) then
            return [ ];
        fi;
    od;
    restrictions := List( BasisOfExternalHom( cat, Range( u ), N ), f -> PreCompose( cat, u, f ) );
    return BasisOfComplementOfSubspaceOfExternalHom( cat, M, N, restrictions,
        BasisOfExternalHom( cat, M, N ) );
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( DimensionOfExt,
    "Count representatives from the projective resolution",
    [ [ BasisOfExtByProjectives, 1 ] ],
  function( cat, M, N, n )
    return Length( BasisOfExtByProjectives( cat, M, N, n ) );
end : CategoryFilter := IsAbelianCategory );

BindGlobal( "CAP_INTERNAL_PROJECTIVE_STEPS", function( cat, M, n )
    local steps, i, d;

    steps := [ ];
    for i in [ 1 .. n ] do
        d := ProjectiveResolutionStep( cat, M );
        Add( steps, d );
        M := Source( d[1] );
    od;
    return steps;
end );

CAP_INTERNAL_ADD_REPLACEMENTS_FOR_METHOD_RECORD( rec(
    CAP_INTERNAL_PROJECTIVE_STEPS := [ [ "ProjectiveResolutionStep", 2 ] ],
) );

BindGlobal( "CAP_INTERNAL_PROJECTIVE_EXTENSIONS", function( cat, M, N, n, reps )
    local steps, d, extension;

    if n = 0 or IsEmpty( reps ) then
        return List( reps, f -> [ f ] );
    fi;
    steps := CAP_INTERNAL_PROJECTIVE_STEPS( cat, M, n );
    d := Last( steps );
    extension := function( f )
        local span, a, b, j, maps;
        span := [ d[1], f ];
        a := InjectionOfCofactorOfPushout( cat, span, 2 );
        b := UniversalMorphismFromPushout( cat, span, Range( d[2] ),
            [ d[2], ZeroMorphism( cat, N, Range( d[2] ) ) ] );
        maps := [ a ];
        for j in Reversed( [ 1 .. n - 1 ] ) do
            Add( maps, PreCompose( cat, b, steps[j][1] ) );
            b := steps[j][2];
        od;
        return Concatenation( maps, [ b ] );
    end;
    return List( reps, extension );
end );

CAP_INTERNAL_ADD_REPLACEMENTS_FOR_METHOD_RECORD( rec(
    CAP_INTERNAL_PROJECTIVE_EXTENSIONS := [
        [ "ProjectiveResolutionStep", 2 ],
        [ "InjectionOfCofactorOfPushout", 2 ],
        [ "UniversalMorphismFromPushout", 2 ],
        [ "ZeroMorphism", 2 ],
        [ "PreCompose", 4 ] ],
) );

##
AddDerivationToCAP( BasisOfExt,
    "Splice a pushout into the projective resolution",
    [ [ BasisOfExtByProjectives, 1 ],
      [ ProjectiveResolutionStep, 2 ],
      [ InjectionOfCofactorOfPushout, 2 ],
      [ UniversalMorphismFromPushout, 2 ],
      [ ZeroMorphism, 2 ],
      [ PreCompose, 4 ] ],
  function( cat, M, N, n )
    return CAP_INTERNAL_PROJECTIVE_EXTENSIONS( cat, M, N, n, BasisOfExtByProjectives( cat, M, N, n ) );
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( InjectiveResolutionStep,
    "Form a short exact sequence using MonomorphismIntoInjectiveEnvelopeObject",
    [ [ MonomorphismIntoInjectiveEnvelopeObject, 1 ],
      [ CokernelProjection, 1 ] ],
  function( cat, M )
    local f;

    f := MonomorphismIntoInjectiveEnvelopeObject( cat, M );
    return [ f, CokernelProjection( cat, f ) ];
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( InjectiveResolutionStep,
    "Form a short exact sequence using MonomorphismIntoSomeInjectiveObject",
    [ [ MonomorphismIntoSomeInjectiveObject, 1 ],
      [ CokernelProjection, 1 ] ],
  function( cat, M )
    local f;

    f := MonomorphismIntoSomeInjectiveObject( cat, M );
    return [ f, CokernelProjection( cat, f ) ];
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( CosyzygyProjection,
    "Extract the boundary map of a resolution step",
    [ [ InjectiveResolutionStep, 1 ] ],
  function( cat, M )
    return InjectiveResolutionStep( cat, M )[2];
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( CosyzygyObject,
    "Take the boundary object of a resolution step",
    [ [ CosyzygyProjection, 1 ] ],
  function( cat, M )
    return Range( CosyzygyProjection( cat, M ) );
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( BasisOfExtByInjectives,
    "Shift along the injective resolution and quotient by the preceding coboundaries",
    [ [ BasisOfExternalHom, 3 ],
      [ CosyzygyProjection, 2 ],
      [ IsZeroForObjects, 2 ],
      [ PreCompose, 2 ],
      [ BasisOfComplementOfSubspaceOfExternalHom, 1 ] ],
  function( cat, M, N, n )
    local i, u, restrictions;

    if n = 0 then
        return BasisOfExternalHom( cat, M, N );
    fi;
    for i in [ 1 .. n ] do
        u := CosyzygyProjection( cat, N );
        N := Range( u );
        if IsZeroForObjects( cat, N ) then
            return [ ];
        fi;
    od;
    restrictions := List( BasisOfExternalHom( cat, M, Source( u ) ), f -> PreCompose( cat, f, u ) );
    return BasisOfComplementOfSubspaceOfExternalHom( cat, M, N, restrictions,
        BasisOfExternalHom( cat, M, N ) );
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( DimensionOfExt,
    "Count representatives from the injective resolution",
    [ [ BasisOfExtByInjectives, 1 ] ],
  function( cat, M, N, n )
    return Length( BasisOfExtByInjectives( cat, M, N, n ) );
end : CategoryFilter := IsAbelianCategory );

BindGlobal( "CAP_INTERNAL_INJECTIVE_STEPS", function( cat, N, n )
    local steps, i, d;

    steps := [ ];
    for i in [ 1 .. n ] do
        d := InjectiveResolutionStep( cat, N );
        Add( steps, d );
        N := Range( d[2] );
    od;
    return steps;
end );

CAP_INTERNAL_ADD_REPLACEMENTS_FOR_METHOD_RECORD( rec(
    CAP_INTERNAL_INJECTIVE_STEPS := [ [ "InjectiveResolutionStep", 2 ] ],
) );

BindGlobal( "CAP_INTERNAL_INJECTIVE_EXTENSIONS", function( cat, M, N, n, reps )
    local steps, d, extension;

    if n = 0 or IsEmpty( reps ) then
        return List( reps, f -> [ f ] );
    fi;
    steps := CAP_INTERNAL_INJECTIVE_STEPS( cat, N, n );
    d := Last( steps );
    extension := function( f )
        local span, a, b, j, maps;
        span := [ d[2], f ];
        a := UniversalMorphismIntoFiberProduct( cat, span, Source( d[1] ),
            [ d[1], ZeroMorphism( cat, Source( d[1] ), M ) ] );
        b := ProjectionInFactorOfFiberProduct( cat, span, 2 );
        maps := [ b ];
        for j in Reversed( [ 1 .. n - 1 ] ) do
            Add( maps, PreCompose( cat, steps[j][2], a ) );
            a := steps[j][1];
        od;
        return Reversed( Concatenation( maps, [ a ] ) );
    end;
    return List( reps, extension );
end );

CAP_INTERNAL_ADD_REPLACEMENTS_FOR_METHOD_RECORD( rec(
    CAP_INTERNAL_INJECTIVE_EXTENSIONS := [
        [ "InjectiveResolutionStep", 2 ],
        [ "UniversalMorphismIntoFiberProduct", 2 ],
        [ "ZeroMorphism", 2 ],
        [ "ProjectionInFactorOfFiberProduct", 2 ],
        [ "PreCompose", 4 ] ],
) );

##
AddDerivationToCAP( BasisOfExt,
    "Splice a pullback into the injective resolution",
    [ [ BasisOfExtByInjectives, 1 ],
      [ InjectiveResolutionStep, 2 ],
      [ UniversalMorphismIntoFiberProduct, 2 ],
      [ ZeroMorphism, 2 ],
      [ ProjectionInFactorOfFiberProduct, 2 ],
      [ PreCompose, 4 ] ],
  function( cat, M, N, n )
    return CAP_INTERNAL_INJECTIVE_EXTENSIONS( cat, M, N, n, BasisOfExtByInjectives( cat, M, N, n ) );
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( BasisOfExtOne,
    "Represent degree one by short exact sequences",
    [ [ BasisOfExt, 1 ] ],
  function( cat, M, N )
    return BasisOfExt( cat, M, N, 1 );
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( ProjectiveRepresentativeOfExtension,
    "Compare an exact sequence with a projective resolution",
    [ [ IsEqualForObjects, 4 ],
      [ IdentityMorphism, 1 ],
      [ ProjectiveResolutionStep, 2 ],
      [ PreCompose, 6 ],
      [ IsZeroForMorphisms, 2 ],
      [ IsEpimorphism, 4 ],
      [ IsMonomorphism, 1 ],
      [ ProjectiveLift, 2 ],
      [ KernelEmbedding, 2 ],
      [ LiftAlongMonomorphism, 8 ] ],
  function( cat, X, Y, n, seq )
    local f, q, i, d, lift, h, u;

    if Length( seq ) <> n+1 then
        Error( "expected n+1 maps" );
    fi;
    if n = 0 then
        if not IsEqualForObjects( cat, Source( seq[1] ), X ) or not IsEqualForObjects( cat, Range( seq[1] ), Y ) then
            Error( "expected a map from X to Y" );
        fi;
        return seq[1];
    fi;
    if not IsEqualForObjects( cat, Source( seq[1] ), Y ) or not IsEqualForObjects( cat, Range( Last( seq ) ), X ) then
        Error( "expected an extension of X by Y" );
    fi;
    f := IdentityMorphism( cat, X );
    q := Last( seq );
    if not IsMonomorphism( cat, seq[1] ) then
        Error( "the first map must be monic" );
    fi;
    for i in [ n, n-1 .. 1 ] do
        if not IsEpimorphism( cat, q ) or not IsZeroForMorphisms( cat, PreCompose( cat, seq[i], q ) ) then
            Error( "expected an exact extension" );
        fi;
        d := ProjectiveResolutionStep( cat, Source( f ) );
        lift := ProjectiveLift( cat, PreCompose( cat, d[2], f ), q );
        h := PreCompose( cat, d[1], lift );
        u := KernelEmbedding( cat, q );
        if i = 1 then
            if not IsEpimorphism( cat, LiftAlongMonomorphism( cat, u, seq[1] ) ) then
                Error( "expected exactness at the first middle object" );
            fi;
            return LiftAlongMonomorphism( cat, seq[1], h );
        fi;
        f := LiftAlongMonomorphism( cat, u, h );
        q := LiftAlongMonomorphism( cat, u, seq[i] );
    od;
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( ProjectiveRepresentativeFromExtCoefficients,
    "Combine representatives of the common extension basis",
    [ [ BasisOfExt, 1 ],
      [ ProjectiveRepresentativeOfExtension, 2 ],
      [ SyzygyObject, 2 ],
      [ ZeroMorphism, 1 ],
      [ LinearCombinationOfMorphisms, 1 ] ],
  function( cat, X, Y, n, row )
    local basis, maps, i;

    basis := BasisOfExt( cat, X, Y, n );
    if Length( row ) <> Length( basis ) then
        Error( "wrong number of extension coefficients" );
    fi;
    maps := List( basis, seq -> ProjectiveRepresentativeOfExtension( cat, X, Y, n, seq ) );
    for i in [ 1 .. n ] do
        X := SyzygyObject( cat, X );
    od;
    if IsEmpty( maps ) then
        return ZeroMorphism( cat, X, Y );
    fi;
    return LinearCombinationOfMorphisms( cat, X, row, maps, Y );
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( ExtCoefficientsOfProjectiveRepresentative,
    "Reduce a representative modulo coboundaries in the common extension basis",
    [ [ BasisOfExt, 1 ],
      [ ProjectiveRepresentativeOfExtension, 2 ],
      [ SyzygyEmbedding, 2 ],
      [ BasisOfExternalHom, 1 ],
      [ PreCompose, 2 ],
      [ IsEqualForObjects, 2 ],
      [ CoefficientsOfMorphismModuloSubspace, 1 ] ],
  function( cat, X, Y, n, f )
    local maps, boundaries, i, u;

    maps := List( BasisOfExt( cat, X, Y, n ), seq -> ProjectiveRepresentativeOfExtension( cat, X, Y, n, seq ) );
    boundaries := [ ];
    for i in [ 1 .. n ] do
        u := SyzygyEmbedding( cat, X );
        X := Source( u );
    od;
    if n > 0 then
        boundaries := List( BasisOfExternalHom( cat, Range( u ), Y ), g -> PreCompose( cat, u, g ) );
    fi;
    if not IsEqualForObjects( cat, Source( f ), X ) or not IsEqualForObjects( cat, Range( f ), Y ) then
        Error( "incorrect shifted representative endpoints" );
    fi;
    return CoefficientsOfMorphismModuloSubspace( cat, f, boundaries, maps );
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( CoefficientsOfExtension,
    "Evaluate on the projective resolution",
    [ [ ProjectiveRepresentativeOfExtension, 1 ],
      [ ExtCoefficientsOfProjectiveRepresentative, 1 ] ],
  function( cat, X, Y, n, seq )
    return ExtCoefficientsOfProjectiveRepresentative( cat, X, Y, n, ProjectiveRepresentativeOfExtension( cat, X, Y, n, seq ) );
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( ExtensionFromCoefficients,
    "Realize coordinates using the projective resolution",
    [ [ ProjectiveRepresentativeFromExtCoefficients, 1 ],
      [ ProjectiveResolutionStep, 2 ],
      [ InjectionOfCofactorOfPushout, 2 ],
      [ UniversalMorphismFromPushout, 2 ],
      [ ZeroMorphism, 2 ],
      [ PreCompose, 4 ] ],
  function( cat, X, Y, n, row )
    return CAP_INTERNAL_PROJECTIVE_EXTENSIONS( cat, X, Y, n, [ ProjectiveRepresentativeFromExtCoefficients( cat, X, Y, n, row ) ] )[1];
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( YonedaProductWithGivenProjectiveResolutionSteps,
    "Compose representatives and retain the projective comparison maps",
    [ [ PreCompose, 5 ],
      [ ProjectiveLift, 2 ],
      [ LiftAlongMonomorphism, 2 ] ],
  function( cat, f, g, left, right )
    local result, i, d, e, lift;

    result := [ ];
    for i in [ 1 .. Length( left ) ] do
        d := left[i];
        e := right[i];
        lift := ProjectiveLift( cat, PreCompose( cat, d[2], f ), e[2] );
        f := LiftAlongMonomorphism( cat, e[1], PreCompose( cat, d[1], lift ) );
        Add( result, lift );
        Add( result, f );
    od;
    Add( result, PreCompose( cat, f, g ) );
    return result;
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( YonedaProduct,
    "Compose classes by shifting along the projective resolution",
    [ [ ProjectiveRepresentativeFromExtCoefficients, 2 ],
      [ ProjectiveResolutionStep, 4 ],
      [ YonedaProductWithGivenProjectiveResolutionSteps, 1 ],
      [ ExtCoefficientsOfProjectiveRepresentative, 1 ] ],
  function( cat, objects, m, n, alpha, beta )
    local f, g, steps;

    f := ProjectiveRepresentativeFromExtCoefficients( cat, objects[1], objects[2], m, alpha );
    g := ProjectiveRepresentativeFromExtCoefficients( cat, objects[2], objects[3], n, beta );
    steps := List( [ Source( f ), Range( f ) ], X -> CAP_INTERNAL_PROJECTIVE_STEPS( cat, X, n ) );
    return ExtCoefficientsOfProjectiveRepresentative( cat, objects[1], objects[3], m+n,
        Last( YonedaProductWithGivenProjectiveResolutionSteps( cat, f, g, steps[1], steps[2] ) ) );
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( InjectiveRepresentativeOfExtension,
    "Compare an exact sequence with an injective resolution",
    [ [ IsEqualForObjects, 4 ],
      [ IdentityMorphism, 1 ],
      [ InjectiveResolutionStep, 2 ],
      [ PreCompose, 6 ],
      [ IsZeroForMorphisms, 2 ],
      [ IsEpimorphism, 1 ],
      [ IsMonomorphism, 4 ],
      [ InjectiveColift, 2 ],
      [ CokernelProjection, 2 ],
      [ ColiftAlongEpimorphism, 8 ] ],
  function( cat, X, Y, n, seq )
    local f, q, i, d, lift, h, u;

    if Length( seq ) <> n+1 then
        Error( "expected n+1 maps" );
    fi;
    if n = 0 then
        if not IsEqualForObjects( cat, Source( seq[1] ), X ) or not IsEqualForObjects( cat, Range( seq[1] ), Y ) then
            Error( "expected a map from X to Y" );
        fi;
        return seq[1];
    fi;
    if not IsEqualForObjects( cat, Source( seq[1] ), Y ) or not IsEqualForObjects( cat, Range( Last( seq ) ), X ) then
        Error( "expected an extension of X by Y" );
    fi;
    f := IdentityMorphism( cat, Y );
    q := seq[1];
    if not IsEpimorphism( cat, Last( seq ) ) then
        Error( "the last map must be epic" );
    fi;
    for i in [ 2 .. n+1 ] do
        if not IsMonomorphism( cat, q ) or not IsZeroForMorphisms( cat, PreCompose( cat, q, seq[i] ) ) then
            Error( "expected an exact extension" );
        fi;
        d := InjectiveResolutionStep( cat, Range( f ) );
        lift := InjectiveColift( cat, q, PreCompose( cat, f, d[1] ) );
        h := PreCompose( cat, lift, d[2] );
        u := CokernelProjection( cat, q );
        if i = n+1 then
            if not IsMonomorphism( cat, ColiftAlongEpimorphism( cat, u, seq[i] ) ) then
                Error( "expected exactness at the last middle object" );
            fi;
            return ColiftAlongEpimorphism( cat, seq[i], h );
        fi;
        f := ColiftAlongEpimorphism( cat, u, h );
        q := ColiftAlongEpimorphism( cat, u, seq[i] );
    od;
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( InjectiveRepresentativeFromExtCoefficients,
    "Combine representatives of the common extension basis",
    [ [ BasisOfExt, 1 ],
      [ InjectiveRepresentativeOfExtension, 2 ],
      [ CosyzygyObject, 2 ],
      [ ZeroMorphism, 1 ],
      [ LinearCombinationOfMorphisms, 1 ] ],
  function( cat, X, Y, n, row )
    local basis, maps, i;

    basis := BasisOfExt( cat, X, Y, n );
    if Length( row ) <> Length( basis ) then
        Error( "wrong number of extension coefficients" );
    fi;
    maps := List( basis, seq -> InjectiveRepresentativeOfExtension( cat, X, Y, n, seq ) );
    for i in [ 1 .. n ] do
        Y := CosyzygyObject( cat, Y );
    od;
    if IsEmpty( maps ) then
        return ZeroMorphism( cat, X, Y );
    fi;
    return LinearCombinationOfMorphisms( cat, X, row, maps, Y );
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( ExtCoefficientsOfInjectiveRepresentative,
    "Reduce a representative modulo coboundaries in the common extension basis",
    [ [ BasisOfExt, 1 ],
      [ InjectiveRepresentativeOfExtension, 2 ],
      [ CosyzygyProjection, 2 ],
      [ BasisOfExternalHom, 1 ],
      [ PreCompose, 2 ],
      [ IsEqualForObjects, 2 ],
      [ CoefficientsOfMorphismModuloSubspace, 1 ] ],
  function( cat, X, Y, n, f )
    local maps, boundaries, i, u;

    maps := List( BasisOfExt( cat, X, Y, n ), seq -> InjectiveRepresentativeOfExtension( cat, X, Y, n, seq ) );
    boundaries := [ ];
    for i in [ 1 .. n ] do
        u := CosyzygyProjection( cat, Y );
        Y := Range( u );
    od;
    if n > 0 then
        boundaries := List( BasisOfExternalHom( cat, X, Source( u ) ), g -> PreCompose( cat, g, u ) );
    fi;
    if not IsEqualForObjects( cat, Source( f ), X ) or not IsEqualForObjects( cat, Range( f ), Y ) then
        Error( "incorrect shifted representative endpoints" );
    fi;
    return CoefficientsOfMorphismModuloSubspace( cat, f, boundaries, maps );
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( CoefficientsOfExtension,
    "Evaluate on the injective resolution",
    [ [ InjectiveRepresentativeOfExtension, 1 ],
      [ ExtCoefficientsOfInjectiveRepresentative, 1 ] ],
  function( cat, X, Y, n, seq )
    return ExtCoefficientsOfInjectiveRepresentative( cat, X, Y, n, InjectiveRepresentativeOfExtension( cat, X, Y, n, seq ) );
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( ExtensionFromCoefficients,
    "Realize coordinates using the injective resolution",
    [ [ InjectiveRepresentativeFromExtCoefficients, 1 ],
      [ InjectiveResolutionStep, 2 ],
      [ UniversalMorphismIntoFiberProduct, 2 ],
      [ ZeroMorphism, 2 ],
      [ ProjectionInFactorOfFiberProduct, 2 ],
      [ PreCompose, 4 ] ],
  function( cat, X, Y, n, row )
    return CAP_INTERNAL_INJECTIVE_EXTENSIONS( cat, X, Y, n, [ InjectiveRepresentativeFromExtCoefficients( cat, X, Y, n, row ) ] )[1];
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( YonedaProductWithGivenInjectiveResolutionSteps,
    "Compose representatives and retain the injective comparison maps",
    [ [ PreCompose, 5 ],
      [ InjectiveColift, 2 ],
      [ ColiftAlongEpimorphism, 2 ] ],
  function( cat, f, g, left, right )
    local result, i, d, e, lift;

    result := [ ];
    for i in [ 1 .. Length( left ) ] do
        d := left[i];
        e := right[i];
        lift := InjectiveColift( cat, d[1], PreCompose( cat, g, e[1] ) );
        g := ColiftAlongEpimorphism( cat, d[2], PreCompose( cat, lift, e[2] ) );
        Add( result, lift );
        Add( result, g );
    od;
    Add( result, PreCompose( cat, f, g ) );
    return result;
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( YonedaProduct,
    "Compose classes by shifting along the injective resolution",
    [ [ InjectiveRepresentativeFromExtCoefficients, 2 ],
      [ InjectiveResolutionStep, 4 ],
      [ YonedaProductWithGivenInjectiveResolutionSteps, 1 ],
      [ ExtCoefficientsOfInjectiveRepresentative, 1 ] ],
  function( cat, objects, m, n, alpha, beta )
    local f, g, steps;

    f := InjectiveRepresentativeFromExtCoefficients( cat, objects[1], objects[2], m, alpha );
    g := InjectiveRepresentativeFromExtCoefficients( cat, objects[2], objects[3], n, beta );
    steps := List( [ Source( g ), Range( g ) ], X -> CAP_INTERNAL_INJECTIVE_STEPS( cat, X, m ) );
    return ExtCoefficientsOfInjectiveRepresentative( cat, objects[1], objects[3], m+n,
        Last( YonedaProductWithGivenInjectiveResolutionSteps( cat, f, g, steps[1], steps[2] ) ) );
end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( ProjectiveDimension,
                    "ProjectiveDimension by iteratively testing whether the syzygy object is projective",
                    [ [ IsProjective, 2 ],
                      [ KernelObject, 2 ],
                      [ EpimorphismFromSomeProjectiveObject, 2 ] ],
                    
  function( cat, obj )
    local dim, syzygy_obj;

    dim := 0;
    
    syzygy_obj := obj;

    while not IsProjective( cat, syzygy_obj ) do
      syzygy_obj := KernelObject( cat, EpimorphismFromSomeProjectiveObject( cat, syzygy_obj ) );
      dim := dim + 1;
    od;
    
    return dim;

end : CategoryFilter := cat -> HasIsLocallyOfFiniteProjectiveDimension( cat ) and IsLocallyOfFiniteProjectiveDimension( cat ) and HasIsAbelianCategory( cat ) and IsAbelianCategory( cat ) );

##
AddDerivationToCAP( InjectiveDimension,
                    "InjectiveDimension by iteratively testing whether the cosyzygy object is injective",
                    [ [ IsInjective, 2 ],
                      [ CokernelObject, 2 ],
                      [ MonomorphismIntoSomeInjectiveObject, 2 ] ],
                    
  function( cat, obj )
    local dim, cosyzygy_obj;

    dim := 0;
    
    cosyzygy_obj := obj;

    while not IsInjective( cat, cosyzygy_obj ) do
      cosyzygy_obj := CokernelObject( cat, MonomorphismIntoSomeInjectiveObject( cat, cosyzygy_obj ) );
      dim := dim + 1;
    od;
    
    return dim;

end : CategoryFilter := cat -> HasIsLocallyOfFiniteInjectiveDimension( cat ) and IsLocallyOfFiniteInjectiveDimension( cat ) and HasIsAbelianCategory( cat ) and IsAbelianCategory( cat ) );


###########################
##
## Methods returning an object
##
###########################

##
AddDerivationToCAP( KernelObject,
                    "KernelObject as the source of KernelEmbedding",
                    [ [ KernelEmbedding, 1 ] ],
                    
  function( cat, mor )
    
    return Source( KernelEmbedding( cat, mor ) );
    
end );

##
AddDerivationToCAP( Coproduct,
                    "Coproduct as the range of the first injection",
                    [ [ InjectionOfCofactorOfCoproduct, 1 ] ],
                    
  function( cat, object_product_list )
    
    return Range( InjectionOfCofactorOfCoproduct( cat, object_product_list, 1 ) );
    
end : CategoryFilter := cat -> not ( IsBound( cat!.supports_empty_limits ) and cat!.supports_empty_limits = true ) );

##
AddDerivationToCAP( DirectProduct,
                    "DirectProduct as Source of ProjectionInFactorOfDirectProduct",
                    [ [ ProjectionInFactorOfDirectProduct, 1 ] ],
                    
  function( cat, object_product_list )
    
    return Source( ProjectionInFactorOfDirectProduct( cat, object_product_list, 1 ) );
    
end : CategoryFilter := cat -> not ( IsBound( cat!.supports_empty_limits ) and cat!.supports_empty_limits = true ) );

##
AddDerivationToCAP( DirectProduct,
                    "DirectProduct as the source of IsomorphismFromDirectProductToDirectSum",
                    [ [ IsomorphismFromDirectProductToDirectSum, 1 ] ],
                    
  function( cat, object_product_list )
    
    return Source( IsomorphismFromDirectProductToDirectSum( cat, object_product_list ) );
    
end );

##
AddDerivationToCAP( TerminalObject,
                    "TerminalObject as the source of IsomorphismFromTerminalObjectToZeroObject",
                    [ [ IsomorphismFromTerminalObjectToZeroObject, 1 ] ],
                    
  function( cat )
    
    return Source( IsomorphismFromTerminalObjectToZeroObject( cat ) );
    
end );

##
AddDerivationToCAP( TerminalObject,
                    "TerminalObject as the range of IsomorphismFromZeroObjectToTerminalObject",
                    [ [ IsomorphismFromZeroObjectToTerminalObject, 1 ] ],
                    
  function( cat )
    
    return Range( IsomorphismFromZeroObjectToTerminalObject( cat ) );
    
end );

##
AddDerivationToCAP( ImageObject,
                    "ImageObject as the source of ImageEmbedding",
                    [ [ ImageEmbedding, 1 ] ],
                    
  function( cat, mor )
    
    return Source( ImageEmbedding( cat, mor ) );
    
end );

##
AddDerivationToCAP( ImageObject,
                    "ImageObject as the source of IsomorphismFromImageObjectToKernelOfCokernel",
                    [ [ IsomorphismFromImageObjectToKernelOfCokernel, 1 ] ],
                    
  function( cat, morphism )
    
    return Source( IsomorphismFromImageObjectToKernelOfCokernel( cat, morphism ) );
    
end );

##
AddDerivationToCAP( ImageObject,
                    "ImageObject as the range of IsomorphismFromKernelOfCokernelToImageObject",
                    [ [ IsomorphismFromKernelOfCokernelToImageObject, 1 ] ],
                    
  function( cat, morphism )
    
    return Range( IsomorphismFromKernelOfCokernelToImageObject( cat, morphism ) );
    
end );

##
AddDerivationToCAP( SomeProjectiveObject,
                    "SomeProjectiveObject as the source of EpimorphismFromSomeProjectiveObject",
                    [ [ EpimorphismFromSomeProjectiveObject, 1 ] ],
                    
  function( cat, obj )
    
    return Source( EpimorphismFromSomeProjectiveObject( cat, obj ) );
    
end );

##
AddDerivationToCAP( Equalizer,
                    "Equalizer as the source of EmbeddingOfEqualizer",
                    [ [ EmbeddingOfEqualizer, 1 ] ],
                    
  function( cat, A, diagram )
    
    return Source( EmbeddingOfEqualizer( cat, A, diagram ) );
    
end );

##
AddDerivationToCAP( HomologyObject,
                    "HomologyObject as the source of IsomorphismFromHomologyObjectToItsConstructionAsAnImageObject",
                    [ [ IsomorphismFromHomologyObjectToItsConstructionAsAnImageObject, 1 ] ],
                    
  function( cat, alpha, beta )
    
    return Source( IsomorphismFromHomologyObjectToItsConstructionAsAnImageObject( cat, alpha, beta ) );
    
end );

###########################
##
## Methods returning a twocell
##
###########################

##
AddDerivationToCAP( HorizontalPostCompose,
                    "HorizontalPostCompose using HorizontalPreCompose",
                    [ [ HorizontalPreCompose, 1 ] ],
                    
  function( cat, twocell_right, twocell_left )
    
    return HorizontalPreCompose( cat, twocell_left, twocell_right );
    
end );

##
AddDerivationToCAP( HorizontalPreCompose,
                    "HorizontalPreCompose using HorizontalPostCompose",
                    [ [ HorizontalPostCompose, 1 ] ],
                    
  function( cat, twocell_left, twocell_right )
    
    return HorizontalPostCompose( cat, twocell_right, twocell_left );
    
end );

##
AddDerivationToCAP( VerticalPostCompose,
                    "VerticalPostCompose using VerticalPreCompose",
                    [ [ VerticalPreCompose, 1 ] ],
                    
  function( cat, twocell_below, twocell_above )
    
    return VerticalPreCompose( cat, twocell_above, twocell_below );
    
end );

##
AddDerivationToCAP( VerticalPreCompose,
                    "VerticalPreCompose using VerticalPostCompose",
                    [ [ VerticalPostCompose, 1 ] ],
                    
  function( cat, twocell_above, twocell_below )
    
    return VerticalPostCompose( cat, twocell_below, twocell_above );
    
end );

###########################
##
## Methods involving homomorphism structures
##
###########################

##
AddDerivationToCAP( SolveLinearSystemInAbCategory,
                    "SolveLinearSystemInAbCategory using the homomorphism structure",
                    [ [ DistinguishedObjectOfHomomorphismStructure, 1 ],
                      [ InterpretMorphismAsMorphismFromDistinguishedObjectToHomomorphismStructure, 2 ],
                      [ HomomorphismStructureOnMorphismsWithGivenObjects, 4 ],
                      [ HomomorphismStructureOnObjects, 6 ],
                      [ InterpretMorphismFromDistinguishedObjectToHomomorphismStructureAsMorphism, 2 ],
                      [ UniversalMorphismIntoDirectSum, 1, RangeCategoryOfHomomorphismStructure ],
                      [ MorphismBetweenDirectSums, 1, RangeCategoryOfHomomorphismStructure ],
                      [ Lift, 1, RangeCategoryOfHomomorphismStructure ],
                      [ ComponentOfMorphismIntoDirectSum, 2, RangeCategoryOfHomomorphismStructure ] ],
                    
  function( cat, left_coefficients, right_coefficients, right_side )
    local range_cat, m, n, distinguished_object, interpretations, nu, H_B_C, H_A_D, list, H, lift, summands;
    
    range_cat := RangeCategoryOfHomomorphismStructure( cat );
    
    m := Length( left_coefficients );
    
    n := Length( left_coefficients[1] );
    
    ## create lift diagram
    
    distinguished_object := DistinguishedObjectOfHomomorphismStructure( cat );
    interpretations := List( [ 1 .. m ], i -> InterpretMorphismAsMorphismFromDistinguishedObjectToHomomorphismStructure( cat, right_side[i] ) );
    
    nu := UniversalMorphismIntoDirectSum( range_cat,
        List( interpretations, mor -> Range( mor ) ),
        distinguished_object,
        interpretations
    );
    
    # left_coefficients[i][j] : A_i -> B_j
    # right_coefficients[i][j] : C_j -> D_i
    
    H_B_C := List( [ 1 .. n ], j -> HomomorphismStructureOnObjects( cat, Range( left_coefficients[1][j] ), Source( right_coefficients[1][j] ) ) );
    
    H_A_D := List( [ 1 .. m ], i -> HomomorphismStructureOnObjects( cat, Source( left_coefficients[i][1] ), Range( right_coefficients[i][1] ) ) );
    
    list :=
      List( [ 1 .. n ],
      j -> List( [ 1 .. m ], i -> HomomorphismStructureOnMorphismsWithGivenObjects( cat, H_B_C[j], left_coefficients[i][j], right_coefficients[i][j], H_A_D[i] ) ) 
    );
    
    H := MorphismBetweenDirectSums( range_cat, H_B_C, list, H_A_D );
    
    ## the actual computation of the solution
    lift := Lift( range_cat, nu, H );
    
    ## reinterpretation of the solution
    summands := List( [ 1 .. n ], j -> HomomorphismStructureOnObjects( cat, Range( left_coefficients[1][j] ), Source( right_coefficients[1][j] ) ) );
    
    return List( [ 1 .. n ], j ->
        InterpretMorphismFromDistinguishedObjectToHomomorphismStructureAsMorphism( cat,
          Range( left_coefficients[1][j] ),
          Source( right_coefficients[1][j] ),
          ComponentOfMorphismIntoDirectSum( range_cat, lift, summands, j )
        )
      );
  end :
  CategoryGetters := rec( range_cat := RangeCategoryOfHomomorphismStructure ),
  CategoryFilter := cat -> HasIsAbCategory( cat ) and IsAbCategory( cat ) and HasRangeCategoryOfHomomorphismStructure( cat )
);

##
AddDerivationToCAP( MereExistenceOfSolutionOfLinearSystemInAbCategory,
                    "MereExistenceOfSolutionOfLinearSystemInAbCategory using the homomorphism structure",
                    [ [ DistinguishedObjectOfHomomorphismStructure, 1 ],
                      [ InterpretMorphismAsMorphismFromDistinguishedObjectToHomomorphismStructure, 2 ],
                      [ HomomorphismStructureOnObjects, 4 ],
                      [ HomomorphismStructureOnMorphismsWithGivenObjects, 4 ],
                      [ UniversalMorphismIntoDirectSum, 1, RangeCategoryOfHomomorphismStructure ],
                      [ MorphismBetweenDirectSums, 1, RangeCategoryOfHomomorphismStructure ],
                      [ IsLiftable, 1, RangeCategoryOfHomomorphismStructure ] ],
                    
  function( cat, left_coefficients, right_coefficients, right_side )
    local range_cat, m, n, distinguished_object, interpretations, nu, H_B_C, H_A_D, list, H;
    
    range_cat := RangeCategoryOfHomomorphismStructure( cat );
    
    m := Length( left_coefficients );
    
    n := Length( left_coefficients[1] );
    
    ## create lift diagram
    
    distinguished_object := DistinguishedObjectOfHomomorphismStructure( cat );
    interpretations := List( [ 1 .. m ], i -> InterpretMorphismAsMorphismFromDistinguishedObjectToHomomorphismStructure( cat, right_side[i] ) );
    
    nu := UniversalMorphismIntoDirectSum( range_cat,
        List( interpretations, mor -> Range( mor ) ),
        distinguished_object,
        interpretations
    );
    
    # left_coefficients[i][j] : A_i -> B_j
    # right_coefficients[i][j] : C_j -> D_i
    
    H_B_C := List( [ 1 .. n ], j -> HomomorphismStructureOnObjects( cat, Range( left_coefficients[1][j] ), Source( right_coefficients[1][j] ) ) );
    
    H_A_D := List( [ 1 .. m ], i -> HomomorphismStructureOnObjects( cat, Source( left_coefficients[i][1] ), Range( right_coefficients[i][1] ) ) );
    
    list :=
      List( [ 1 .. n ],
      j -> List( [ 1 .. m ], i -> HomomorphismStructureOnMorphismsWithGivenObjects( cat, H_B_C[j], left_coefficients[i][j], right_coefficients[i][j], H_A_D[i] ) ) 
    );
    
    H := MorphismBetweenDirectSums( range_cat, H_B_C, list, H_A_D );
    
    ## the actual computation of the solution
    return IsLiftable( range_cat, nu, H );
    
  end :
  CategoryGetters := rec( range_cat := RangeCategoryOfHomomorphismStructure ),
  CategoryFilter := cat -> HasIsAbCategory( cat ) and IsAbCategory( cat ) and HasRangeCategoryOfHomomorphismStructure( cat )
);

##
AddDerivationToCAP( MereExistenceOfUniqueSolutionOfLinearSystemInAbCategory,
                    "MereExistenceOfUniqueSolutionOfLinearSystemInAbCategory using the homomorphism structure",
                    [ [ DistinguishedObjectOfHomomorphismStructure, 1 ],
                      [ InterpretMorphismAsMorphismFromDistinguishedObjectToHomomorphismStructure, 2 ],
                      [ HomomorphismStructureOnObjects, 4 ],
                      [ HomomorphismStructureOnMorphismsWithGivenObjects, 4 ],
                      [ UniversalMorphismIntoDirectSum, 1, RangeCategoryOfHomomorphismStructure ],
                      [ MorphismBetweenDirectSums, 1, RangeCategoryOfHomomorphismStructure ],
                      [ IsLiftable, 1, RangeCategoryOfHomomorphismStructure ],
                      [ IsMonomorphism, 1, RangeCategoryOfHomomorphismStructure ] ],
                    
  function ( cat, left_coefficients, right_coefficients, right_side )
    local range_cat, m, n, distinguished_object, interpretations, nu, H_B_C, H_A_D, list, H;
    
    range_cat := RangeCategoryOfHomomorphismStructure( cat );
    
    m := Length( left_coefficients );
    
    n := Length( left_coefficients[1] );
    
    ## create lift diagram
    
    distinguished_object := DistinguishedObjectOfHomomorphismStructure( cat );
    interpretations := List( [ 1 .. m ], i -> InterpretMorphismAsMorphismFromDistinguishedObjectToHomomorphismStructure( cat, right_side[i] ) );
    
    nu := UniversalMorphismIntoDirectSum( range_cat,
        List( interpretations, mor -> Target( mor ) ),
        distinguished_object,
        interpretations
    );
    
    # left_coefficients[i][j] : A_i -> B_j
    # right_coefficients[i][j] : C_j -> D_i
    
    H_B_C := List( [ 1 .. n ], j -> HomomorphismStructureOnObjects( cat, Target( left_coefficients[1][j] ), Source( right_coefficients[1][j] ) ) );
    
    H_A_D := List( [ 1 .. m ], i -> HomomorphismStructureOnObjects( cat, Source( left_coefficients[i][1] ), Target( right_coefficients[i][1] ) ) );
    
    list :=
      List( [ 1 .. n ],
      j -> List( [ 1 .. m ], i -> HomomorphismStructureOnMorphismsWithGivenObjects( cat, H_B_C[j], left_coefficients[i][j], right_coefficients[i][j], H_A_D[i] ) )
    );
    
    H := MorphismBetweenDirectSums( range_cat, H_B_C, list, H_A_D );
    
    ## the actual computation of the solution
    return IsMonomorphism( range_cat, H ) and IsLiftable( range_cat, nu, H );
    
  end :
  CategoryGetters := rec( range_cat := RangeCategoryOfHomomorphismStructure ),
  CategoryFilter := cat -> HasIsAbCategory( cat ) and IsAbCategory( cat ) and HasRangeCategoryOfHomomorphismStructure( cat ) and
                           HasIsAbelianCategory( RangeCategoryOfHomomorphismStructure( cat ) ) and IsAbelianCategory( RangeCategoryOfHomomorphismStructure( cat ) )
);

##
AddDerivationToCAP( MereExistenceOfUniqueSolutionOfHomogeneousLinearSystemInAbCategory,
                    "MereExistenceOfUniqueSolutionOfHomogeneousLinearSystemInAbCategory using the homomorphism structure",
                    [ [ DistinguishedObjectOfHomomorphismStructure, 1 ],
                      [ HomomorphismStructureOnObjects, 4 ],
                      [ HomomorphismStructureOnMorphisms, 4 ],
                      [ MorphismBetweenDirectSums, 1, RangeCategoryOfHomomorphismStructure ],
                      [ IsMonomorphism, 1, RangeCategoryOfHomomorphismStructure ] ],
                    
  function ( cat, left_coefficients, right_coefficients )
    local range_cat, m, n, distinguished_object, H_B_C, H_A_D, list, H;
    
    range_cat := RangeCategoryOfHomomorphismStructure( cat );
    
    m := Length( left_coefficients );
    
    n := Length( left_coefficients[1] );
    
    distinguished_object := DistinguishedObjectOfHomomorphismStructure( cat );
    
    H_B_C := List( [ 1 .. n ], j -> HomomorphismStructureOnObjects( cat, Target( left_coefficients[1][j] ), Source( right_coefficients[1][j] ) ) );
    
    H_A_D := List( [ 1 .. m ], i -> HomomorphismStructureOnObjects( cat, Source( left_coefficients[i][1] ), Target( right_coefficients[i][1] ) ) );
    
    list :=
      List( [ 1 .. n ],
      j -> List( [ 1 .. m ], i -> HomomorphismStructureOnMorphisms( cat, left_coefficients[i][j], right_coefficients[i][j] ) )
    );
    
    H := MorphismBetweenDirectSums( range_cat, H_B_C, list, H_A_D );
    
    return IsMonomorphism( range_cat, H );
    
  end :
  CategoryGetters := rec( range_cat := RangeCategoryOfHomomorphismStructure ),
  CategoryFilter := cat -> HasIsAbCategory( cat ) and IsAbCategory( cat ) and HasRangeCategoryOfHomomorphismStructure( cat ) and
                           HasIsAbelianCategory( RangeCategoryOfHomomorphismStructure( cat ) ) and IsAbelianCategory( RangeCategoryOfHomomorphismStructure( cat ) )
);

##
AddDerivationToCAP( BasisOfSolutionsOfHomogeneousLinearSystemInLinearCategory,
                    "BasisOfSolutionsOfHomogeneousLinearSystemInLinearCategory using the homomorphism structure",
                    [ [ HomomorphismStructureOnMorphisms, 4 ],
                      [ DistinguishedObjectOfHomomorphismStructure, 1 ],
                      [ HomomorphismStructureOnObjects, 4 ],
                      [ InterpretMorphismFromDistinguishedObjectToHomomorphismStructureAsMorphism, 4 ],
                      [ MorphismBetweenDirectSums, 1, RangeCategoryOfHomomorphismStructure ],
                      [ PreCompose, 6, RangeCategoryOfHomomorphismStructure ],
                      [ KernelEmbedding, 1, RangeCategoryOfHomomorphismStructure ],
                      [ BasisOfExternalHom, 1, RangeCategoryOfHomomorphismStructure ],
                      [ ProjectionInFactorOfDirectSum, 4, RangeCategoryOfHomomorphismStructure ] ],
                    
  function ( cat, left_coefficients, right_coefficients )
    local range_cat, m, n, distinguished_object, H_B_C, H_A_D, list, iota, basis;
    
    range_cat := RangeCategoryOfHomomorphismStructure( cat );
    
    m := Length( left_coefficients );
    
    n := Length( left_coefficients[1] );
    
    distinguished_object := DistinguishedObjectOfHomomorphismStructure( cat );
    
    H_B_C := List( [ 1 .. n ], j -> HomomorphismStructureOnObjects( cat, Target( left_coefficients[1][j] ), Source( right_coefficients[1][j] ) ) );
    
    H_A_D := List( [ 1 .. m ], i -> HomomorphismStructureOnObjects( cat, Source( left_coefficients[i][1] ), Target( right_coefficients[i][1] ) ) );
    
    list :=
      List( [ 1 .. n ],
      j -> List( [ 1 .. m ], i -> HomomorphismStructureOnMorphisms( cat, left_coefficients[i][j], right_coefficients[i][j] ) )
    );
    
    iota := KernelEmbedding( range_cat, MorphismBetweenDirectSums( range_cat, H_B_C, list, H_A_D ) );
    
    basis := BasisOfExternalHom( range_cat, distinguished_object, Source( iota ) );
    
    basis := List( basis, m -> PreCompose( range_cat, m, iota ) );
    
    return List( basis, m ->
              List( [ 1 .. n ], j ->
                    InterpretMorphismFromDistinguishedObjectToHomomorphismStructureAsMorphism( cat,
                            Target( left_coefficients[1][j] ),
                            Source( right_coefficients[1][j] ),
                            PreCompose( range_cat, m, ProjectionInFactorOfDirectSum( range_cat, H_B_C, j ) ) ) ) );
    
  end :
  CategoryGetters := rec( range_cat := RangeCategoryOfHomomorphismStructure ),
  CategoryFilter := cat -> HasIsLinearCategoryOverCommutativeRing( cat ) and IsLinearCategoryOverCommutativeRing( cat ) and HasRangeCategoryOfHomomorphismStructure( cat ) );

##
AddDerivationToCAP( BasisOfSolutionsOfHomogeneousDoubleLinearSystemInLinearCategory,
                    "BasisOfSolutionsOfHomogeneousDoubleLinearSystemInLinearCategory using the homomorphism structure",
                    [ [ HomomorphismStructureOnObjects, 4 ],
                      [ HomomorphismStructureOnMorphisms, 8 ],
                      [ InterpretMorphismFromDistinguishedObjectToHomomorphismStructureAsMorphism, 4 ],
                      [ DistinguishedObjectOfHomomorphismStructure, 1 ],
                      [ MorphismBetweenDirectSums, 2, RangeCategoryOfHomomorphismStructure ],
                      [ PreCompose, 6, RangeCategoryOfHomomorphismStructure ],
                      [ SubtractionForMorphisms, 1, RangeCategoryOfHomomorphismStructure ],
                      [ KernelEmbedding, 1, RangeCategoryOfHomomorphismStructure ],
                      [ BasisOfExternalHom, 1, RangeCategoryOfHomomorphismStructure ],
                      [ ProjectionInFactorOfDirectSum, 4, RangeCategoryOfHomomorphismStructure ] ],
                    
  function ( cat, alpha, beta, gamma, delta )
    local range_cat, m, n, distinguished_object, H_B_C, H_A_D, list_1, H_1, list_2, H_2, iota, B;
    
    range_cat := RangeCategoryOfHomomorphismStructure( cat );
    
    m := Length( alpha );
    
    n := Length( alpha[1] );
    
    distinguished_object := DistinguishedObjectOfHomomorphismStructure( cat );
    
    H_B_C := List( [ 1 .. n ], j -> HomomorphismStructureOnObjects( cat, Target( alpha[1][j] ), Source( beta[1][j] ) ) );
    
    H_A_D := List( [ 1 .. m ], i -> HomomorphismStructureOnObjects( cat, Source( alpha[i][1] ), Target( beta[i][1] ) ) );
    
    list_1 := List( [ 1 .. n ], j ->
                    List( [ 1 .. m ], i ->
                          HomomorphismStructureOnMorphisms( cat, alpha[i][j], beta[i][j] ) ) );
    
    H_1 := MorphismBetweenDirectSums( range_cat, H_B_C, list_1, H_A_D );

    list_2 := List( [ 1 .. n ], j ->
                    List( [ 1 .. m ], i ->
                          HomomorphismStructureOnMorphisms( cat, gamma[i][j], delta[i][j] ) ) );
    
    H_2 := MorphismBetweenDirectSums( range_cat, H_B_C, list_2, H_A_D );
    
    iota := KernelEmbedding( range_cat, SubtractionForMorphisms( range_cat, H_1, H_2 ) );
    
    B := BasisOfExternalHom( range_cat, distinguished_object, Source( iota ) );
    
    B := List( B, m -> PreCompose( range_cat, m, iota ) );
    
    return List( B, m ->
                 List( [ 1 .. n ], j ->
                       InterpretMorphismFromDistinguishedObjectToHomomorphismStructureAsMorphism( cat,
                               Target( alpha[1][j] ),
                               Source( beta[1][j] ),
                               PreCompose( range_cat, m, ProjectionInFactorOfDirectSum( range_cat, H_B_C, j ) ) ) ) );
    
  end :
  CategoryGetters := rec( range_cat := RangeCategoryOfHomomorphismStructure ),
  CategoryFilter := cat -> HasIsLinearCategoryOverCommutativeRing( cat ) and IsLinearCategoryOverCommutativeRing( cat ) and HasRangeCategoryOfHomomorphismStructure( cat ) );

##
AddDerivationToCAP( CoequalizerOfIdentityAndAutomorphisms,
                    "CoequalizerOfIdentityAndAutomorphisms from ProjectionOntoCoequalizerOfIdentityAndAutomorphisms",
                    [ [ ProjectionOntoCoequalizerOfIdentityAndAutomorphisms, 1 ] ],
                    
  function( cat, A, diagram )
    
    return Range( ProjectionOntoCoequalizerOfIdentityAndAutomorphisms( cat, A, diagram ) );
    
end );

##
AddDerivationToCAP( UniversalMorphismFromCoequalizerOfIdentityAndAutomorphisms,
                    "UniversalMorphismFromCoequalizerOfIdentityAndAutomorphisms using ColiftAlongEpimorphism and ProjectionOntoCoequalizerOfIdentityAndAutomorphisms",
                    [ [ ColiftAlongEpimorphism, 1 ],
                      [ ProjectionOntoCoequalizerOfIdentityAndAutomorphisms, 1 ] ],
                    
  function( cat, A, diagram, T, tau )
    
    return ColiftAlongEpimorphism( cat,
                   ProjectionOntoCoequalizerOfIdentityAndAutomorphisms( cat, A, diagram ),
                   tau );
    
end );

##
AddDerivationToCAP( UniversalMorphismFromCoequalizerOfIdentityAndAutomorphismsWithGivenCoequalizer,
                    "UniversalMorphismFromCoequalizerOfIdentityAndAutomorphismsWithGivenCoequalizer using ColiftAlongEpimorphism and ProjectionOntoCoequalizerOfIdentityAndAutomorphismsWithGivenCoequalizer",
                    [ [ ColiftAlongEpimorphism, 1 ],
                      [ ProjectionOntoCoequalizerOfIdentityAndAutomorphismsWithGivenCoequalizer, 1 ] ],
                    
  function( cat, A, diagram, T, tau, C )
    
    return ColiftAlongEpimorphism( cat,
                   ProjectionOntoCoequalizerOfIdentityAndAutomorphismsWithGivenCoequalizer( cat, A, diagram, C ),
                   tau );
    
end );

##
AddDerivationToCAP( CoequalizerOfIdentityAndAutomorphismsFunctorialWithGivenCoequalizers,
                    "CoequalizerOfIdentityAndAutomorphismsFunctorialWithGivenCoequalizers using the universality of the coequalizer",
                    [ [ UniversalMorphismFromCoequalizerOfIdentityAndAutomorphismsWithGivenCoequalizer, 1 ],
                      [ PreCompose, 1 ],
                      [ ProjectionOntoCoequalizerOfIdentityAndAutomorphismsWithGivenCoequalizer, 1 ] ],
                    
  function( cat, P, automorphisms, mu, automorphismsp, Pp )
    
    return UniversalMorphismFromCoequalizerOfIdentityAndAutomorphismsWithGivenCoequalizer( cat,
                   Source( mu ),
                   automorphisms,
                   Pp,
                   PreCompose( cat,
                           mu,
                           ProjectionOntoCoequalizerOfIdentityAndAutomorphismsWithGivenCoequalizer( cat,
                                   Range( mu ),
                                   automorphismsp,
                                   Pp ) ),
                   P );
    
end );

##
AddDerivationToCAP( IsomorphismFromCoequalizerOfIdentityAndAutomorphismsToCoequalizer,
                    "IsomorphismFromCoequalizerOfIdentityAndAutomorphismsToCoequalizer from ProjectionOntoCoequalizerOfIdentityAndAutomorphisms and ProjectionOntoCoequalizer and ColiftAlongEpimorphism",
                    [ [ ProjectionOntoCoequalizerOfIdentityAndAutomorphisms, 1 ],
                      [ ProjectionOntoCoequalizer, 1 ],
                      [ ColiftAlongEpimorphism, 1 ] ],
                    
  function( cat, A, diagram )
    
    return ColiftAlongEpimorphism( cat,
                   ProjectionOntoCoequalizerOfIdentityAndAutomorphisms( cat, A, diagram ),
                   ProjectionOntoCoequalizer( cat, A, diagram ) );
    
end );

##
AddDerivationToCAP( IsomorphismFromCoequalizerToCoequalizerOfIdentityAndAutomorphisms,
                    "IsomorphismFromCoequalizerToCoequalizerOfIdentityAndAutomorphisms from ProjectionOntoCoequalizerOfIdentityAndAutomorphisms and ProjectionOntoCoequalizer and ColiftAlongEpimorphism",
                    [ [ ProjectionOntoCoequalizerOfIdentityAndAutomorphisms, 1 ],
                      [ ProjectionOntoCoequalizer, 1 ],
                      [ ColiftAlongEpimorphism, 1 ] ],
                    
  function( cat, A, diagram )
    
    return ColiftAlongEpimorphism( cat,
                   ProjectionOntoCoequalizer( cat, A, diagram ),
                   ProjectionOntoCoequalizerOfIdentityAndAutomorphisms( cat, A, diagram ) );
    
end );

## Final methods for Equalizer

##
AddFinalDerivationBundle( "IsomorphismFromEqualizerToKernelOfJointPairwiseDifferencesOfMorphismsIntoDirectProduct as the identity of the kernel of the pairwise differences",
                    [ [ JointPairwiseDifferencesOfMorphismsIntoDirectProduct, 1 ], 
                      [ KernelObject, 1 ],
                      [ IdentityMorphism, 1 ] ],
                    [ Equalizer,
                      EmbeddingOfEqualizer,
                      EmbeddingOfEqualizerWithGivenEqualizer,
                      UniversalMorphismIntoEqualizer,
                      UniversalMorphismIntoEqualizerWithGivenEqualizer,
                      IsomorphismFromEqualizerToKernelOfJointPairwiseDifferencesOfMorphismsIntoDirectProduct,
                      IsomorphismFromKernelOfJointPairwiseDifferencesOfMorphismsIntoDirectProductToEqualizer ],
[
  IsomorphismFromEqualizerToKernelOfJointPairwiseDifferencesOfMorphismsIntoDirectProduct,
  [ [ KernelObject, 1 ],
    [ JointPairwiseDifferencesOfMorphismsIntoDirectProduct, 1 ],
    [ IdentityMorphism, 1 ] ],
  function( cat, A, diagram )
    local kernel_of_pairwise_differences;
    
    kernel_of_pairwise_differences := KernelObject( cat, JointPairwiseDifferencesOfMorphismsIntoDirectProduct( cat, A, diagram ) );
    
    return IdentityMorphism( cat, kernel_of_pairwise_differences );
    
  end
],
[
  IsomorphismFromKernelOfJointPairwiseDifferencesOfMorphismsIntoDirectProductToEqualizer,
  [ [ KernelObject, 1 ],
    [ JointPairwiseDifferencesOfMorphismsIntoDirectProduct, 1 ],
    [ IdentityMorphism, 1 ] ],
  function( cat, A, diagram )
    local kernel_of_pairwise_differences;
    
    kernel_of_pairwise_differences := KernelObject( cat, JointPairwiseDifferencesOfMorphismsIntoDirectProduct( cat, A, diagram ) );
    
    return IdentityMorphism( cat, kernel_of_pairwise_differences );
    
  end
] );

## Final methods for Coequalizer

##
AddFinalDerivationBundle( "IsomorphismFromCoequalizerToCokernelOfJointPairwiseDifferencesOfMorphismsFromCoproduct as the identity of the kernel of the pairwise differences",
                    [ [ JointPairwiseDifferencesOfMorphismsFromCoproduct, 1 ], 
                      [ CokernelObject, 1 ],
                      [ IdentityMorphism, 1 ] ],
                    [ Coequalizer,
                      ProjectionOntoCoequalizer,
                      ProjectionOntoCoequalizerWithGivenCoequalizer,
                      UniversalMorphismFromCoequalizer,
                      UniversalMorphismFromCoequalizerWithGivenCoequalizer,
                      IsomorphismFromCoequalizerToCokernelOfJointPairwiseDifferencesOfMorphismsFromCoproduct,
                      IsomorphismFromCokernelOfJointPairwiseDifferencesOfMorphismsFromCoproductToCoequalizer ],
[
  IsomorphismFromCoequalizerToCokernelOfJointPairwiseDifferencesOfMorphismsFromCoproduct,
  [ [ CokernelObject, 1 ],
    [ JointPairwiseDifferencesOfMorphismsFromCoproduct, 1 ],
    [ IdentityMorphism, 1 ] ],
  function( cat, A, diagram )
    local cokernel_of_pairwise_differences;
    
    cokernel_of_pairwise_differences := CokernelObject( cat, JointPairwiseDifferencesOfMorphismsFromCoproduct( cat, A, diagram ) );
    
    return IdentityMorphism( cat, cokernel_of_pairwise_differences );
    
  end
],
[
  IsomorphismFromCokernelOfJointPairwiseDifferencesOfMorphismsFromCoproductToCoequalizer,
  [ [ CokernelObject, 1 ],
    [ JointPairwiseDifferencesOfMorphismsFromCoproduct, 1 ],
    [ IdentityMorphism, 1 ] ],
  function( cat, A, diagram )
    local cokernel_of_pairwise_differences;
    
    cokernel_of_pairwise_differences := CokernelObject( cat, JointPairwiseDifferencesOfMorphismsFromCoproduct( cat, A, diagram ) );
    
    return IdentityMorphism( cat, cokernel_of_pairwise_differences );
    
  end
] );

## Final methods for FiberProduct

##
AddFinalDerivationBundle( "IsomorphismFromFiberProductToEqualizerOfDirectProductDiagram as the identity of the equalizer of direct product diagram",
                    [ [ ProjectionInFactorOfDirectProductWithGivenDirectProduct, 2 ], ## Length( diagram ) would be the correct number
                      [ PreCompose, 2 ], ## Length( diagram ) would be the correct number
                      [ DirectProduct, 1 ],
                      [ Equalizer, 1 ],
                      [ IdentityMorphism, 1 ] ],
                    [ FiberProduct,
                      ProjectionInFactorOfFiberProduct,
                      ProjectionInFactorOfFiberProductWithGivenFiberProduct,
                      UniversalMorphismIntoFiberProduct,
                      UniversalMorphismIntoFiberProductWithGivenFiberProduct,
                      IsomorphismFromFiberProductToEqualizerOfDirectProductDiagram,
                      IsomorphismFromEqualizerOfDirectProductDiagramToFiberProduct ],
[
  IsomorphismFromFiberProductToEqualizerOfDirectProductDiagram,
  [ [ ProjectionInFactorOfDirectProductWithGivenDirectProduct, 2 ],
    [ PreCompose, 2 ],
    [ DirectProduct, 1 ],
    [ Equalizer, 1 ],
    [ IdentityMorphism, 1 ] ],
  function( cat, diagram )
    local D, direct_product, diagram_of_equalizer, equalizer_of_direct_product_diagram;
    
    D := List( diagram, Source );
    
    direct_product := DirectProduct( cat, D );
    
    diagram_of_equalizer := List( [ 1 .. Length( D ) ], i -> PreCompose( cat, ProjectionInFactorOfDirectProductWithGivenDirectProduct( cat, D, i, direct_product ), diagram[i] ) );
    
    equalizer_of_direct_product_diagram := Equalizer( cat, direct_product, diagram_of_equalizer );
    
    return IdentityMorphism( cat, equalizer_of_direct_product_diagram );
    
  end,
],
[
  IsomorphismFromEqualizerOfDirectProductDiagramToFiberProduct,
  [ [ ProjectionInFactorOfDirectProductWithGivenDirectProduct, 2 ],
    [ PreCompose, 2 ],
    [ DirectProduct, 1 ],
    [ Equalizer, 1 ],
    [ IdentityMorphism, 1 ] ],
  function( cat, diagram )
    local D, direct_product, diagram_of_equalizer, equalizer_of_direct_product_diagram;
    
    D := List( diagram, Source );
    
    direct_product := DirectProduct( cat, D );
    
    diagram_of_equalizer := List( [ 1 .. Length( D ) ], i -> PreCompose( cat, ProjectionInFactorOfDirectProductWithGivenDirectProduct( cat, D, i, direct_product ), diagram[i] ) );
    
    equalizer_of_direct_product_diagram := Equalizer( cat, direct_product, diagram_of_equalizer );
    
    return IdentityMorphism( cat, equalizer_of_direct_product_diagram );
    
  end,
] );

## Final methods for Pushout

##
AddFinalDerivationBundle( "IsomorphismFromPushoutToCoequalizerOfCoproductDiagram as the identity of the coequalizer of coproduct diagram",
                    [ [ InjectionOfCofactorOfCoproductWithGivenCoproduct, 2 ], ## Length( diagram ) would be the correct number
                      [ PreCompose, 2 ], ## Length( diagram ) would be the correct number
                      [ Coproduct, 1 ],
                      [ Coequalizer, 1 ],
                      [ IdentityMorphism, 1 ] ],
                    [ Pushout,
                      InjectionOfCofactorOfPushout,
                      InjectionOfCofactorOfPushoutWithGivenPushout,
                      UniversalMorphismFromPushout,
                      UniversalMorphismFromPushoutWithGivenPushout,
                      IsomorphismFromPushoutToCoequalizerOfCoproductDiagram,
                      IsomorphismFromCoequalizerOfCoproductDiagramToPushout ],
[
  IsomorphismFromPushoutToCoequalizerOfCoproductDiagram,
  [ [ InjectionOfCofactorOfCoproductWithGivenCoproduct, 2 ],
    [ PreCompose, 2 ],
    [ Coproduct, 1 ],
    [ Coequalizer, 1 ],
    [ IdentityMorphism, 1 ] ],
  function( cat, diagram )
    local D, coproduct, diagram_of_coequalizer, coequalizer_of_coproduct_diagram;
    
    D := List( diagram, Range );
    
    coproduct := Coproduct( cat, D );
    
    diagram_of_coequalizer := List( [ 1 .. Length( D ) ], i -> PreCompose( cat, diagram[i], InjectionOfCofactorOfCoproductWithGivenCoproduct( cat, D, i, coproduct ) ) );
    
    coequalizer_of_coproduct_diagram := Coequalizer( cat, coproduct, diagram_of_coequalizer );
    
    return IdentityMorphism( cat, coequalizer_of_coproduct_diagram );
    
  end,
],
[
  IsomorphismFromCoequalizerOfCoproductDiagramToPushout,
  [ [ InjectionOfCofactorOfCoproductWithGivenCoproduct, 2 ],
    [ PreCompose, 2 ],
    [ Coproduct, 1 ],
    [ Coequalizer, 1 ],
    [ IdentityMorphism, 1 ] ],
  function( cat, diagram )
    local D, coproduct, diagram_of_coequalizer, coequalizer_of_coproduct_diagram;
    
    D := List( diagram, Range );
    
    coproduct := Coproduct( cat, D );
    
    diagram_of_coequalizer := List( [ 1 .. Length( D ) ], i -> PreCompose( cat, diagram[i], InjectionOfCofactorOfCoproductWithGivenCoproduct( cat, D, i, coproduct ) ) );
    
    coequalizer_of_coproduct_diagram := Coequalizer( cat, coproduct, diagram_of_coequalizer );
    
    return IdentityMorphism( cat, coequalizer_of_coproduct_diagram );
    
  end,
] );

## Final methods for Image

##
AddFinalDerivationBundle( "IsomorphismFromImageObjectToKernelOfCokernel as the identity of the kernel of the cokernel",
                    [ [ KernelObject, 1 ],
                      [ CokernelProjection, 1 ],
                      [ IdentityMorphism, 1 ] ],
                    [ ImageObject,
                      ImageEmbedding,
                      ImageEmbeddingWithGivenImageObject,
                      CoastrictionToImage,
                      CoastrictionToImageWithGivenImageObject,
                      UniversalMorphismFromImage,
                      UniversalMorphismFromImageWithGivenImageObject,
                      IsomorphismFromImageObjectToKernelOfCokernel,
                      IsomorphismFromKernelOfCokernelToImageObject ],
[
  IsomorphismFromImageObjectToKernelOfCokernel,
  [ [ KernelObject, 1 ],
    [ CokernelProjection, 1 ],
    [ IdentityMorphism, 1 ] ],
  function( cat, mor )
    local kernel_of_cokernel;
    
    kernel_of_cokernel := KernelObject( cat, CokernelProjection( cat, mor ) );
    
    return IdentityMorphism( cat, kernel_of_cokernel );
    
  end,
],
[
  IsomorphismFromKernelOfCokernelToImageObject,
  [ [ KernelObject, 1 ],
    [ CokernelProjection, 1 ],
    [ IdentityMorphism, 1 ] ],
  function( cat, mor )
    local kernel_of_cokernel;
    
    kernel_of_cokernel := KernelObject( cat, CokernelProjection( cat, mor ) );
    
    return IdentityMorphism( cat, kernel_of_cokernel );
    
  end,
] : CategoryFilter := IsPreAbelianCategory );

##
AddDerivationToCAP( MorphismFromCoimageToImageWithGivenObjects,
                    "MorphismFromCoimageToImageWithGivenObjects using that images are given by kernels of cokernels",
                    [ [ CokernelProjection, 1 ],
                      [ KernelLift, 1 ],
                      [ AstrictionToCoimageWithGivenCoimageObject, 1 ],
                      [ PreCompose, 1 ],
                      [ IsomorphismFromKernelOfCokernelToImageObject, 1 ] ],
                    
  function( cat, coimage, morphism, image )
    local cokernel_projection, kernel_lift;
    
    cokernel_projection := CokernelProjection( cat, morphism );
    
    kernel_lift := KernelLift( cat, cokernel_projection, coimage, AstrictionToCoimageWithGivenCoimageObject( cat, morphism, coimage ) );
    
    return PreCompose( cat, kernel_lift, IsomorphismFromKernelOfCokernelToImageObject( cat, morphism ) );
    
end : CategoryFilter := IsPreAbelianCategory );

##
AddDerivationToCAP( InverseOfMorphismFromCoimageToImageWithGivenObjects,
                    "InverseOfMorphismFromCoimageToImageWithGivenObjects as the inverse of MorphismFromCoimageToImage",
                    [ [ InverseForMorphisms, 1 ],
                      [ MorphismFromCoimageToImageWithGivenObjects, 1 ] ],
                    
  function( cat, image, morphism, coimage )
    
    return InverseForMorphisms( cat, MorphismFromCoimageToImageWithGivenObjects( cat, coimage, morphism, image ) );
    
end : CategoryFilter := IsAbelianCategory );

## Final methods for Coimage

##
AddFinalDerivationBundle( "IsomorphismFromCoimageToCokernelOfKernel as the identity of the cokernel of the kernel",
                    [ [ CokernelObject, 1 ],
                      [ KernelEmbedding, 1 ],
                      [ IdentityMorphism, 1 ] ],
                    [ CoimageObject,
                      CoimageProjection,
                      CoimageProjectionWithGivenCoimageObject,
                      AstrictionToCoimage,
                      AstrictionToCoimageWithGivenCoimageObject,
                      UniversalMorphismIntoCoimage,
                      UniversalMorphismIntoCoimageWithGivenCoimageObject,
                      IsomorphismFromCoimageToCokernelOfKernel,
                      IsomorphismFromCokernelOfKernelToCoimage ],
[
  IsomorphismFromCoimageToCokernelOfKernel,
  [ [ CokernelObject, 1 ],
    [ KernelEmbedding, 1 ],
    [ IdentityMorphism, 1 ] ],
  function( cat, mor )
    local cokernel_of_kernel;
    
    cokernel_of_kernel := CokernelObject( cat, KernelEmbedding( cat, mor ) );
    
    return IdentityMorphism( cat, cokernel_of_kernel );
    
  end,
],
[
  IsomorphismFromCokernelOfKernelToCoimage,
  [ [ CokernelObject, 1 ],
    [ KernelEmbedding, 1 ],
    [ IdentityMorphism, 1 ] ],
  function( cat, mor )
    local cokernel_of_kernel;
    
    cokernel_of_kernel := CokernelObject( cat, KernelEmbedding( cat, mor ) );
    
    return IdentityMorphism( cat, cokernel_of_kernel );
    
  end,
] : CategoryFilter := IsPreAbelianCategory );

## Final methods for initial object

##
AddFinalDerivationBundle( "IsomorphismFromInitialObjectToZeroObject as the identity of the zero object",
                    [ [ ZeroObject, 1 ],
                      [ IdentityMorphism, 1 ] ],
                    [ IsomorphismFromInitialObjectToZeroObject,
                      IsomorphismFromZeroObjectToInitialObject,
                      InitialObject,
                      UniversalMorphismFromInitialObject
                      ## NOTE: the combination of AddZeroObject and AddUniversalMorphismFromInitialObjectWithGivenInitialObject
                      ## is okay because only having UniversalMorphismFromInitialObjectWithGivenInitialObject, you cannot
                      ## deduce an InitialObject
#                       UniversalMorphismFromInitialObjectWithGivenInitialObject
                    ],
[
  IsomorphismFromInitialObjectToZeroObject,
  [ [ ZeroObject, 1 ],
    [ IdentityMorphism, 1 ] ],
  function( cat )
    
    return IdentityMorphism( cat, ZeroObject( cat ) );
    
  end,
],
[
  IsomorphismFromZeroObjectToInitialObject,
  [ [ ZeroObject, 1 ],
    [ IdentityMorphism, 1 ] ],
  function( cat )
    
    return IdentityMorphism( cat, ZeroObject( cat ) );
    
  end,
] );

## Final methods for terminal object

##
AddFinalDerivationBundle( "IsomorphismFromTerminalObjectToZeroObject as the identity of the zero object",
                    [ [ ZeroObject, 1 ],
                      [ IdentityMorphism, 1 ] ],
                    [ IsomorphismFromTerminalObjectToZeroObject,
                      IsomorphismFromZeroObjectToTerminalObject,
                      TerminalObject,
                      UniversalMorphismIntoTerminalObject
                      ## NOTE: the combination of AddZeroObject and AddUniversalMorphismIntoTerminalObjectWithGivenTerminalObject
                      ## is okay because only having UniversalMorphismIntoTerminalObjectWithGivenTerminalObject, you cannot
                      ## deduce a TerminalObject
#                       UniversalMorphismIntoTerminalObjectWithGivenTerminalObject
                    ],
[
  IsomorphismFromTerminalObjectToZeroObject,
  [ [ ZeroObject, 1 ],
    [ IdentityMorphism, 1 ] ],
  function( cat )
    
    return IdentityMorphism( cat, ZeroObject( cat ) );
    
  end,
],
[
  IsomorphismFromZeroObjectToTerminalObject,
  [ [ ZeroObject, 1 ],
    [ IdentityMorphism, 1 ] ],
  function( cat )
    
    return IdentityMorphism( cat, ZeroObject( cat ) );
    
  end,
] );

## Final methods for product

##
AddFinalDerivationBundle( "IsomorphismFromDirectSumToDirectProduct as the identity of the direct sum",
                    [ [ DirectSum, 1 ],
                      [ IdentityMorphism, 1 ] ],
                    [ IsomorphismFromDirectSumToDirectProduct,
                      IsomorphismFromDirectProductToDirectSum,
                      DirectProduct,
                      DirectProductFunctorialWithGivenDirectProducts,
                      ProjectionInFactorOfDirectProduct,
#                       ProjectionInFactorOfDirectProductWithGivenDirectProduct,
                      UniversalMorphismIntoDirectProduct ],
#                       UniversalMorphismIntoDirectProductWithGivenDirectProduct ],
[
  IsomorphismFromDirectSumToDirectProduct,
  [ [ DirectSum, 1 ],
    [ IdentityMorphism, 1 ] ],
  function( cat, diagram )
    
    return IdentityMorphism( cat, DirectSum( cat, diagram ) );
    
  end,
],
[
  IsomorphismFromDirectProductToDirectSum,
  [ [ DirectSum, 1 ],
    [ IdentityMorphism, 1 ] ],
  function( cat, diagram )
    
    return IdentityMorphism( cat, DirectSum( cat, diagram ) );
    
  end,
] );

## Final methods for coproduct

##
AddFinalDerivationBundle( "IsomorphismFromCoproductToDirectSum as the identity of the direct sum",
                    [ [ DirectSum, 1 ],
                      [ IdentityMorphism, 1 ] ],
                    [ IsomorphismFromCoproductToDirectSum,
                      IsomorphismFromDirectSumToCoproduct,
                      Coproduct,
                      CoproductFunctorialWithGivenCoproducts,
                      InjectionOfCofactorOfCoproduct,
#                       InjectionOfCofactorOfCoproductWithGivenCoproduct,
                      UniversalMorphismFromCoproduct ],
#                       UniversalMorphismFromCoproductWithGivenCoproduct ],
[
  IsomorphismFromCoproductToDirectSum,
  [ [ DirectSum, 1 ],
    [ IdentityMorphism, 1 ] ],
  function( cat, diagram )
    
    return IdentityMorphism( cat, DirectSum( cat, diagram ) );
    
  end,
],
[
  IsomorphismFromDirectSumToCoproduct,
  [ [ DirectSum, 1 ],
    [ IdentityMorphism, 1 ] ],
  function( cat, diagram )
    
    return IdentityMorphism( cat, DirectSum( cat, diagram ) );
    
  end,
] );

################

## Final methods for random methods by lists

##
AddFinalDerivationBundle( "Derive all <ByList> random methods from <ByInteger> random methods",
                    [ [ RandomObjectByInteger, 1 ],
                      [ RandomMorphismWithFixedSourceAndRangeByInteger, 1 ],
                      [ RandomMorphismWithFixedSourceByInteger, 1 ],
                      [ RandomMorphismWithFixedRangeByInteger, 1 ],
                      [ RandomMorphismByInteger, 1 ],
                    ],
                    [ RandomObjectByList,
                      RandomMorphismWithFixedSourceAndRangeByList,
                      RandomMorphismWithFixedSourceByList,
                      RandomMorphismWithFixedRangeByList,
                      RandomMorphismByList ],
[
  RandomObjectByList,
  [ [ RandomObjectByInteger, 1 ] ],
  function( cat, L )
    
    if Length( L ) <> 1 or not IsInt( L[1] ) then
        Error( "the list passed to 'RandomObjectByList' in ", Name( cat ), " must consist of only one integer!\n" );
    fi;
    
    return RandomObjectByInteger( cat, L[1] );
    
  end
],
[
  RandomMorphismWithFixedSourceAndRangeByList,
  [ [ RandomMorphismWithFixedSourceAndRangeByInteger, 1 ] ],
  function( cat, S, R, L )
    
    if Length( L ) <> 1 or not IsInt( L[1] ) then
        Error( "the list passed to 'RandomMorphismWithFixedSourceAndRangeByList' in ", Name( cat ), " must consist of only one integer!\n" );
    fi;
    
    return RandomMorphismWithFixedSourceAndRangeByInteger( cat, S, R, L[1] );
    
  end
],
[
  RandomMorphismWithFixedSourceByList,
  [ [ RandomMorphismWithFixedSourceByInteger, 1 ] ],
  function( cat, S, L )
    
    if Length( L ) <> 1 or not IsInt( L[1] ) then
        Error( "the list passed to 'RandomMorphismWithFixedSourceByList' in ", Name( cat ), " must consist of only one integer!\n" );
    fi;
    
    return RandomMorphismWithFixedSourceByInteger( cat, S, L[1] );
    
  end
],
[
  RandomMorphismWithFixedRangeByList,
  [ [ RandomMorphismWithFixedRangeByInteger, 1 ] ],
  function( cat, R, L )
    
    if Length( L ) <> 1 or not IsInt( L[1] ) then
        Error( "the list passed to 'RandomMorphismWithFixedRangeByList' in ", Name( cat ), " must consist of only one integer!\n" );
    fi;
    
    return RandomMorphismWithFixedRangeByInteger( cat, R, L[1] );
    
  end
],
[
  RandomMorphismByList,
  [ [ RandomMorphismByInteger, 1 ] ],
  function( cat, L )
    
    if Length( L ) <> 1 or not IsInt( L[1] ) then
        Error( "the list passed to 'RandomMorphismByList' in ", Name( cat ), " must consist of only one integer!\n" );
    fi;
    
    return RandomMorphismByInteger( cat, L[1] );
    
  end
] );

## Final methods for homology object

##
AddFinalDerivationBundle( "IsomorphismFromHomologyObjectToItsConstructionAsAnImageObject as the identity of the homology object constructed as an image object",
                    [ [ ImageObject, 1 ],
                      [ PreCompose, 1 ],
                      [ KernelEmbedding, 1 ],
                      [ CokernelProjection, 1 ],
                      [ IdentityMorphism, 1 ],
                    ],
                    [ IsomorphismFromHomologyObjectToItsConstructionAsAnImageObject,
                      IsomorphismFromItsConstructionAsAnImageObjectToHomologyObject,
                      HomologyObject,
                      HomologyObjectFunctorialWithGivenHomologyObjects ],
[
  IsomorphismFromHomologyObjectToItsConstructionAsAnImageObject,
  [ [ ImageObject, 1 ],
    [ PreCompose, 1 ],
    [ KernelEmbedding, 1 ],
    [ CokernelProjection, 1 ],
    [ IdentityMorphism, 1 ] ],
  function( cat, alpha, beta )
    local homology_object;
    
    homology_object := ImageObject( cat, PreCompose( cat, KernelEmbedding( cat, beta ), CokernelProjection( cat, alpha ) ) );
    
    return IdentityMorphism( cat, homology_object );
    
  end,
],
[
  IsomorphismFromItsConstructionAsAnImageObjectToHomologyObject,
  [ [ ImageObject, 1 ],
    [ PreCompose, 1 ],
    [ KernelEmbedding, 1 ],
    [ CokernelProjection, 1 ],
    [ IdentityMorphism, 1 ] ],
  function( cat, alpha, beta )
    local homology_object;
    
    homology_object := ImageObject( cat, PreCompose( cat, KernelEmbedding( cat, beta ), CokernelProjection( cat, alpha ) ) );
    
    return IdentityMorphism( cat, homology_object );
    
  end,
] : CategoryFilter := IsAbelianCategory );

## Final methods for IsEqual/IsCongruentForMorphisms
##
AddFinalDerivation( IsCongruentForMorphisms,
                    "Use IsEqualForMorphisms for IsCongruentForMorphisms",
                    [ [ IsEqualForMorphisms, 1 ] ],
                    [ IsCongruentForMorphisms ],
                    
  { cat, mor1, mor2 } -> IsEqualForMorphisms( cat, mor1, mor2 ) : CategoryFilter := cat -> cat!.is_computable );

##
AddFinalDerivation( IsEqualForMorphisms,
                    "Use IsCongruentForMorphisms for IsEqualForMorphisms",
                    [ [ IsCongruentForMorphisms, 1 ] ],
                    [ IsEqualForMorphisms ],
                    
  { cat, mor1, mor2 } -> IsCongruentForMorphisms( cat, mor1, mor2 ) );

##
AddDerivationToCAP( MorphismsOfExternalHom,
        "MorphismsOfExternalHom using MorphismsOfExternalHom in RangeCategoryOfHomomorphismStructure",
        [ [ HomomorphismStructureOnObjects, 1 ],
          [ DistinguishedObjectOfHomomorphismStructure, 1 ],
          [ InterpretMorphismFromDistinguishedObjectToHomomorphismStructureAsMorphism, 2 ],
          [ MorphismsOfExternalHom, 1, RangeCategoryOfHomomorphismStructure ] ],
        
  function( cat, A, B )
    local range_cat, hom_A_B, D, morphisms;
    
    range_cat := RangeCategoryOfHomomorphismStructure( cat );
    
    hom_A_B := HomomorphismStructureOnObjects( cat, A, B );
    
    D := DistinguishedObjectOfHomomorphismStructure( cat );
    
    morphisms := MorphismsOfExternalHom( range_cat,
                         D, hom_A_B );
    
    return List( morphisms,
                 phi -> InterpretMorphismFromDistinguishedObjectToHomomorphismStructureAsMorphism( cat,
                         A,
                         B,
                         phi ) );
    
end :
  CategoryGetters := rec( range_cat := RangeCategoryOfHomomorphismStructure ),
  CategoryFilter := HasRangeCategoryOfHomomorphismStructure );

##
AddDerivationToCAP( DimensionOfExternalHom,
                    "DimensionOfExternalHom as the length of a basis",
                    [ [ BasisOfExternalHom, 1 ] ],

  function( cat, a, b )

    return Length( BasisOfExternalHom( cat, a, b ) );

end : CategoryFilter := IsHomFiniteLinearCategory );

##
AddDerivationToCAP( DimensionOfExternalHom,
                    "DimensionOfExternalHom using the distinguished object of a homomorphism structure",
                    [ [ DistinguishedObjectOfHomomorphismStructure, 1 ],
                      [ HomomorphismStructureOnObjects, 1 ],
                      [ DimensionOfExternalHom, 1, RangeCategoryOfHomomorphismStructure ] ],

  function( cat, a, b )
    local range_cat;

    range_cat := RangeCategoryOfHomomorphismStructure( cat );

    return DimensionOfExternalHom( range_cat,
                                   DistinguishedObjectOfHomomorphismStructure( cat ),
                                   HomomorphismStructureOnObjects( cat, a, b ) );

end :
  CategoryGetters := rec( range_cat := RangeCategoryOfHomomorphismStructure ),
  CategoryFilter := function( cat )
    local range_cat;

    if not ( HasIsHomFiniteLinearCategory( cat ) and IsHomFiniteLinearCategory( cat )
             and HasRangeCategoryOfHomomorphismStructure( cat ) ) then
        return false;
    fi;

    range_cat := RangeCategoryOfHomomorphismStructure( cat );

    # As in the basis derivation below, use a Hom structure over the
    # same scalars. Never request the operation being derived from cat.
    return not IsIdenticalObj( cat, range_cat )
       and HasIsHomFiniteLinearCategory( range_cat ) and IsHomFiniteLinearCategory( range_cat )
       and HasCommutativeSemiringOfLinearCategory( cat )
       and HasCommutativeSemiringOfLinearCategory( range_cat )
       and IsIdenticalObj( CommutativeSemiringOfLinearCategory( cat ), CommutativeSemiringOfLinearCategory( range_cat ) );

  end );

# The regular representation and row reduction below use GAP scalars.
# CAP can also be loaded without MatricesForHomalg.
BindGlobal( "CAP_INTERNAL_RADICAL_FIELD", function( cat )
    local k;

    if not ( HasIsHomFiniteLinearCategory( cat ) and IsHomFiniteLinearCategory( cat )
             and HasCommutativeSemiringOfLinearCategory( cat ) ) then
        return fail;
    fi;
    k := CommutativeSemiringOfLinearCategory( cat );
    if IsBoundGlobal( "IsHomalgInternalRingRep" ) and ValueGlobal( "IsHomalgInternalRingRep" )( k ) then
        k := k!.ring;
    fi;
    if IsIdenticalObj( k, Rationals ) or ( IsField( k ) and IsFFECollection( k ) ) then
        return k;
    fi;
    return fail;
end );

##
AddDerivationToCAP( BasisOfJacobsonRadicalOfEndomorphismAlgebra,
                    "Evaluate the radical of the regular representation at the identity",
                    [ [ BasisOfExternalHom, 1 ], [ PreCompose, 4 ], [ CoefficientsOfMorphism, 2 ],
                      [ IdentityMorphism, 1 ], [ LinearCombinationOfMorphisms, 2 ] ],
  function( cat, a )
    local basis, field, coords, matrices, algebra, unit;

    basis := BasisOfExternalHom( cat, a, a );
    if Length( basis ) <= 1 then
        return [ ];
    fi;
    field := CAP_INTERNAL_RADICAL_FIELD( cat );
    coords := f -> List( CoefficientsOfMorphism( cat, f ), c -> One( field ) * c );
    matrices := List( basis, f -> List( basis, g -> coords( PreCompose( cat, g, f ) ) ) );
    algebra := AlgebraWithOne( field, matrices, "basis" );
    unit := coords( IdentityMorphism( cat, a ) );
    return List( Basis( RadicalOfAlgebra( algebra ) ),
        m -> LinearCombinationOfMorphisms( cat, a, unit * m, basis, a ) );

end : CategoryFilter := cat -> CAP_INTERNAL_RADICAL_FIELD( cat ) <> fail );

##
AddDerivationToCAP( BasisOfRadicalOfExternalHom,
                    "Pull back the Jacobson radical along composition with reverse morphisms",
                    [ [ BasisOfJacobsonRadicalOfEndomorphismAlgebra, 2 ],
                      [ BasisOfExternalHom, 3 ], [ CoefficientsOfMorphism, 2 ],
                      [ PreCompose, 4 ], [ IsEqualForObjects, 1 ], [ LinearCombinationOfMorphisms, 2 ] ],
  function( cat, a, b )
    local basis, reverse, field, coords, rows, tests, constraints;

    if IsEqualForObjects( cat, a, b ) then
        return BasisOfJacobsonRadicalOfEndomorphismAlgebra( cat, a );
    fi;
    basis := BasisOfExternalHom( cat, a, b );
    if IsEmpty( basis ) then
        return [ ];
    fi;
    reverse := BasisOfExternalHom( cat, b, a );
    if IsEmpty( reverse ) then
        return basis;
    fi;

    field := CAP_INTERNAL_RADICAL_FIELD( cat );
    coords := f -> List( CoefficientsOfMorphism( cat, f ), c -> One( field ) * c );
    rows := List( BasisOfJacobsonRadicalOfEndomorphismAlgebra( cat, a ), coords );
    if IsEmpty( rows ) then
        tests := IdentityMat( Length( BasisOfExternalHom( cat, a, a ) ), field );
    else
        tests := NullspaceMat( TransposedMat( rows ) );
    fi;
    constraints := List( basis, f -> Concatenation( List( reverse,
        g -> tests * coords( PreCompose( cat, f, g ) ) ) ) );
    return List( NullspaceMat( constraints ), row -> LinearCombinationOfMorphisms( cat, a, row, basis, b ) );

end : CategoryFilter := cat -> CAP_INTERNAL_RADICAL_FIELD( cat ) <> fail );

##
AddDerivationToCAP( IsInRadical,
                    "Test membership in the span of a radical basis",
                    [ [ IsZeroForMorphisms, 1 ], [ BasisOfRadicalOfExternalHom, 1 ],
                      [ CoefficientsOfMorphism, 3 ] ],

  function( cat, f )
    local basis;

    if IsZeroForMorphisms( cat, f ) then
        return true;
    fi;
    basis := BasisOfRadicalOfExternalHom( cat, Source( f ), Range( f ) );
    return not IsEmpty( basis ) and SolutionMat( List( basis, g -> CoefficientsOfMorphism( cat, g ) ),
                                               CoefficientsOfMorphism( cat, f ) ) <> fail;

end : CategoryFilter := cat -> CAP_INTERNAL_RADICAL_FIELD( cat ) <> fail );

# Compute one row of the ideal power at a time. If every object is a
# finite direct sum of generators, inserting the sum of their projectors
# between two factors shows that these intermediates suffice.
BindGlobal( "CAP_INTERNAL_RADICAL_POWER_BASIS", function( cat, a, b, n, objects )
    local layer, advance, i;

    layer := List( objects, x -> BasisOfRadicalOfExternalHom( cat, a, x ) );
    advance := function( y )
        local products, rows, basis;

        basis := BasisOfExternalHom( cat, a, y );
        if IsEmpty( basis ) then
            return [ ];
        fi;
        products := Concatenation( List( [ 1 .. Length( objects ) ], j ->
            Concatenation( List( layer[j], f ->
                List( BasisOfRadicalOfExternalHom( cat, objects[j], y ), g ->
                    PreCompose( cat, f, g ) ) ) ) ) );
        if IsEmpty( products ) then
            return [ ];
        fi;
        rows := BaseMat( List( products, f -> CoefficientsOfMorphism( cat, f ) ) );
        return List( rows, row -> LinearCombinationOfMorphisms( cat, a, row, basis, y ) );
    end;

    i := 2;
    while i < n do
        if ForAll( layer, IsEmpty ) then
            return [ ];
        fi;
        layer := List( objects, advance );
        i := i + 1;
    od;
    return advance( b );
end );

CAP_INTERNAL_ADD_REPLACEMENTS_FOR_METHOD_RECORD( rec(
    CAP_INTERNAL_RADICAL_POWER_BASIS := [
        [ "BasisOfRadicalOfExternalHom", 2 ], [ "PreCompose", 1 ],
        [ "CoefficientsOfMorphism", 1 ], [ "BasisOfExternalHom", 1 ],
        [ "LinearCombinationOfMorphisms", 1 ] ],
) );

##
AddDerivationToCAP( BasisOfRadicalPowerOfExternalHom,
                    "Compose radical bases through additive generators",
                    [ [ AdditiveGenerators, 1 ], [ BasisOfExternalHom, 2 ],
                      [ BasisOfRadicalOfExternalHom, 3 ], [ PreCompose, 1 ],
                      [ CoefficientsOfMorphism, 1 ], [ LinearCombinationOfMorphisms, 1 ] ],

  function( cat, a, b, n )

    if n = 0 then
        return BasisOfExternalHom( cat, a, b );
    elif n = 1 then
        return BasisOfRadicalOfExternalHom( cat, a, b );
    fi;
    return CAP_INTERNAL_RADICAL_POWER_BASIS( cat, a, b, n, AdditiveGenerators( cat ) );

end : CategoryFilter := cat -> CAP_INTERNAL_RADICAL_FIELD( cat ) <> fail );

##
AddDerivationToCAP( BasisOfRadicalPowerOfExternalHom,
                    "Compose radical bases through all intermediate objects",
                    [ [ SetOfObjectsOfCategory, 1 ], [ BasisOfExternalHom, 2 ],
                      [ BasisOfRadicalOfExternalHom, 3 ], [ PreCompose, 1 ],
                      [ CoefficientsOfMorphism, 1 ], [ LinearCombinationOfMorphisms, 1 ] ],

  function( cat, a, b, n )

    if n = 0 then
        return BasisOfExternalHom( cat, a, b );
    elif n = 1 then
        return BasisOfRadicalOfExternalHom( cat, a, b );
    fi;
    return CAP_INTERNAL_RADICAL_POWER_BASIS( cat, a, b, n, SetOfObjectsOfCategory( cat ) );

end : CategoryFilter := cat -> CAP_INTERNAL_RADICAL_FIELD( cat ) <> fail );

##
AddDerivationToCAP( IsInRadicalPower,
                    "Test membership in the span of a radical power basis",
                    [ [ IsZeroForMorphisms, 1 ], [ BasisOfRadicalPowerOfExternalHom, 1 ],
                      [ CoefficientsOfMorphism, 3 ] ],

  function( cat, f, n )
    local basis;

    if n = 0 or IsZeroForMorphisms( cat, f ) then
        return true;
    fi;
    basis := BasisOfRadicalPowerOfExternalHom( cat, Source( f ), Range( f ), n );
    return not IsEmpty( basis ) and SolutionMat( List( basis, g -> CoefficientsOfMorphism( cat, g ) ),
                                               CoefficientsOfMorphism( cat, f ) ) <> fail;

end : CategoryFilter := cat -> CAP_INTERNAL_RADICAL_FIELD( cat ) <> fail );

# Extend the denominator basis without changing the chosen lifts.
AddDerivationToCAP( BasisOfComplementOfSubspaceOfExternalHom,
    "Select independent lifts by reducing coordinates modulo the supplied generators",
    [ [ CoefficientsOfMorphism, 2 ] ],
  function( cat, a, b, denominator, candidates )
    local rows, pivots, result, maps, h, f, row, i, pivot;

    # Reduce only the coordinates. Preserve the chosen morphisms and
    # their order even when the denominator is not a coordinate space.
    rows := [ ];
    pivots := [ ];
    result := [ ];
    maps := Concatenation( denominator, candidates );
    for h in [ 1 .. Length( maps ) ] do
        f := maps[h];
        row := CoefficientsOfMorphism( cat, f );
        for i in [ 1 .. Length( rows ) ] do
            if not IsZero( row[pivots[i]] ) then
                row := row - row[pivots[i]] * rows[i];
            fi;
        od;
        pivot := PositionProperty( row, c -> not IsZero( c ) );
        if pivot <> fail then
            Add( pivots, pivot );
            Add( rows, row[pivot]^-1 * row );
            if h > Length( denominator ) then
                Add( result, f );
            fi;
        fi;
    od;
    return result;

end : CategoryFilter := cat -> CAP_INTERNAL_RADICAL_FIELD( cat ) <> fail );

AddDerivationToCAP( BasisOfSpanOfMorphisms,
    "Select a basis modulo the zero subspace",
    [ [ BasisOfComplementOfSubspaceOfExternalHom, 1 ] ],
  function( cat, a, b, maps )
    return BasisOfComplementOfSubspaceOfExternalHom( cat, a, b, [ ], maps );
end );

# Keep the more specific domain errors in the radical specializations.
BindGlobal( "CAP_INTERNAL_SUBSPACE_COORDINATES", function( cat, f, denominator, representatives, message )
    local rows, coeffs;

    rows := List( Concatenation( representatives, denominator ), g -> CoefficientsOfMorphism( cat, g ) );
    if IsEmpty( rows ) or IsEmpty( rows[1] ) then
        if IsZeroForMorphisms( cat, f ) then
            return [ ];
        fi;
        Error( message );
    fi;

    coeffs := SolutionMat( rows, CoefficientsOfMorphism( cat, f ) );
    if coeffs = fail then
        Error( message );
    fi;
    return coeffs{[ 1 .. Length( representatives ) ]};

end );

CAP_INTERNAL_ADD_REPLACEMENTS_FOR_METHOD_RECORD( rec(
    CAP_INTERNAL_SUBSPACE_COORDINATES := [ [ "CoefficientsOfMorphism", 3 ], [ "IsZeroForMorphisms", 1 ] ],
) );

AddDerivationToCAP( CoefficientsOfMorphismModuloSubspace,
    "Solve for the coefficients of a class modulo the supplied generators",
    [ [ CoefficientsOfMorphism, 3 ], [ IsZeroForMorphisms, 1 ] ],
  function( cat, f, denominator, representatives )
    return CAP_INTERNAL_SUBSPACE_COORDINATES( cat, f, denominator, representatives,
        "the supplied classes do not span this morphism modulo the subspace" );
end : CategoryFilter := cat -> CAP_INTERNAL_RADICAL_FIELD( cat ) <> fail );

# Restrict the radical of End(a + b) to the (a,b) corner. This also
# works with a supplied endomorphism radical and no linear combinations.
# Weight the larger endomorphism algebra cubically in the two summands.
BindGlobal( "CAP_INTERNAL_RADICAL_CORNER", function( cat, a, b )
    local pair, sum, inc, proj, radical;

    pair := [ a, b ];
    sum := DirectSum( cat, pair );
    radical := BasisOfJacobsonRadicalOfEndomorphismAlgebra( cat, sum );
    if IsEmpty( radical ) then
        return [ ];
    fi;
    inc := InjectionOfCofactorOfDirectSumWithGivenDirectSum( cat, pair, 1, sum );
    proj := ProjectionInFactorOfDirectSumWithGivenDirectSum( cat, pair, 2, sum );
    return BasisOfSpanOfMorphisms( cat, a, b, List( radical,
        f -> PreCompose( cat, PreCompose( cat, inc, f ), proj ) ) );
end );

CAP_INTERNAL_ADD_REPLACEMENTS_FOR_METHOD_RECORD( rec(
    CAP_INTERNAL_RADICAL_CORNER := [
        [ "DirectSum", 1 ], [ "BasisOfJacobsonRadicalOfEndomorphismAlgebra", 8 ],
        [ "InjectionOfCofactorOfDirectSumWithGivenDirectSum", 1 ],
        [ "ProjectionInFactorOfDirectSumWithGivenDirectSum", 1 ],
        [ "BasisOfSpanOfMorphisms", 1 ], [ "PreCompose", 2 ] ],
) );

##
AddDerivationToCAP( BasisOfRadicalOfExternalHom,
                    "Project the Jacobson radical of the direct sum onto a corner",
                    [ [ DirectSum, 1 ], [ BasisOfJacobsonRadicalOfEndomorphismAlgebra, 8 ],
                      [ InjectionOfCofactorOfDirectSumWithGivenDirectSum, 1 ],
                      [ ProjectionInFactorOfDirectSumWithGivenDirectSum, 1 ],
                      [ BasisOfSpanOfMorphisms, 1 ], [ PreCompose, 2 ] ],
  function( cat, a, b )
    return CAP_INTERNAL_RADICAL_CORNER( cat, a, b );
end : CategoryFilter := cat -> CAP_INTERNAL_RADICAL_FIELD( cat ) <> fail );

##
AddDerivationToCAP( BasisOfIrreducibleMorphisms,
                    "Extend a basis of the radical square by radical morphisms",
                    [ [ BasisOfRadicalOfExternalHom, 1 ], [ BasisOfRadicalPowerOfExternalHom, 1 ],
                      [ BasisOfComplementOfSubspaceOfExternalHom, 1 ] ],

  function( cat, a, b )
    local radical;

    radical := BasisOfRadicalOfExternalHom( cat, a, b );
    if IsEmpty( radical ) then
        return [ ];
    fi;
    return BasisOfComplementOfSubspaceOfExternalHom( cat, a, b,
        BasisOfRadicalPowerOfExternalHom( cat, a, b, 2 ), radical );

end : CategoryFilter := cat -> CAP_INTERNAL_RADICAL_FIELD( cat ) <> fail );

##
AddDerivationToCAP( CoefficientsOfMorphismModuloRadicalSquare,
                    "Express a radical morphism in the selected basis modulo the radical square",
                    [ [ BasisOfIrreducibleMorphisms, 1 ], [ BasisOfRadicalPowerOfExternalHom, 1 ],
                      [ CoefficientsOfMorphism, 3 ], [ IsZeroForMorphisms, 1 ] ],

  function( cat, f )
    local a, b;

    a := Source( f );
    b := Range( f );
    return CAP_INTERNAL_SUBSPACE_COORDINATES( cat, f,
        BasisOfRadicalPowerOfExternalHom( cat, a, b, 2 ), BasisOfIrreducibleMorphisms( cat, a, b ),
        "expected a radical morphism" );

end : CategoryFilter := cat -> CAP_INTERNAL_RADICAL_FIELD( cat ) <> fail );

##
AddDerivationToCAP( BasisOfRadicalLayerOfExternalHom,
                    "Choose lifts of a basis of each successive radical quotient",
                    [ [ BasisOfRadicalPowerOfExternalHom, 2 ], [ BasisOfIrreducibleMorphisms, 1 ],
                      [ IsEqualForObjects, 1 ], [ IdentityMorphism, 1 ], [ BasisOfComplementOfSubspaceOfExternalHom, 1 ] ],
  function( cat, a, b, n )
    local candidates;

    if n = 1 then
        return BasisOfIrreducibleMorphisms( cat, a, b );
    fi;
    candidates := BasisOfRadicalPowerOfExternalHom( cat, a, b, n );
    if IsEmpty( candidates ) then
        return [ ];
    fi;
    if n = 0 and IsEqualForObjects( cat, a, b ) then
        candidates := Concatenation( [ IdentityMorphism( cat, a ) ], candidates );
    fi;
    return BasisOfComplementOfSubspaceOfExternalHom( cat, a, b,
        BasisOfRadicalPowerOfExternalHom( cat, a, b, n + 1 ), candidates );

end : CategoryFilter := cat -> CAP_INTERNAL_RADICAL_FIELD( cat ) <> fail );

##
AddDerivationToCAP( CoefficientsOfMorphismModuloNextRadicalPower,
                    "Express a morphism in its chosen radical layer",
                    [ [ BasisOfRadicalLayerOfExternalHom, 1 ], [ BasisOfRadicalPowerOfExternalHom, 1 ],
                      [ CoefficientsOfMorphism, 3 ], [ IsZeroForMorphisms, 1 ] ],
  function( cat, f, n )
    local a, b;

    a := Source( f );
    b := Range( f );
    return CAP_INTERNAL_SUBSPACE_COORDINATES( cat, f,
        BasisOfRadicalPowerOfExternalHom( cat, a, b, n + 1 ), BasisOfRadicalLayerOfExternalHom( cat, a, b, n ),
        "expected a morphism in the given radical power" );

end : CategoryFilter := cat -> CAP_INTERNAL_RADICAL_FIELD( cat ) <> fail );
# A finite generating family ensures nilpotence. A single Hom can have
# equal consecutive powers even while the global radical strictly descends.
BindGlobal( "CAP_INTERNAL_ADAPTED_LAYERS", function( cat, a, b, generators )
    local layers, n, bound;

    # The radical filtration of Hom(a, generators) strictly descends until zero.
    bound := Sum( generators, g -> Length( BasisOfExternalHom( cat, a, g ) ) );

    layers := [ ];
    n := 0;
    while not IsEmpty( BasisOfRadicalPowerOfExternalHom( cat, a, b, n ) ) do
        if n > bound then
            Error( "radical powers exceed the dimension bound for the generating family" );
        fi;
        Add( layers, BasisOfRadicalLayerOfExternalHom( cat, a, b, n ) );
        n := n + 1;
    od;
    return layers;
end );

CAP_INTERNAL_ADD_REPLACEMENTS_FOR_METHOD_RECORD( rec(
    CAP_INTERNAL_ADAPTED_LAYERS := [ [ "BasisOfExternalHom", 2 ],
        [ "BasisOfRadicalPowerOfExternalHom", 1 ], [ "BasisOfRadicalLayerOfExternalHom", 1 ] ],
) );

##
AddDerivationToCAP( RadicalLayersOfExternalHom,
                    "Collect the radical layers in a Hom-finite category with finite additive generators",
                    [ [ AdditiveGenerators, 1 ], [ BasisOfExternalHom, 2 ], [ BasisOfRadicalPowerOfExternalHom, 1 ],
                      [ BasisOfRadicalLayerOfExternalHom, 1 ] ],
  function( cat, a, b )
    return CAP_INTERNAL_ADAPTED_LAYERS( cat, a, b, AdditiveGenerators( cat ) );
end : CategoryFilter := IsHomFiniteLinearCategory );

##
AddDerivationToCAP( RadicalLayersOfExternalHom,
                    "Collect the radical layers in a Hom-finite category with finitely many objects",
                    [ [ SetOfObjectsOfCategory, 1 ], [ BasisOfExternalHom, 2 ], [ BasisOfRadicalPowerOfExternalHom, 1 ],
                      [ BasisOfRadicalLayerOfExternalHom, 1 ] ],
  function( cat, a, b )
    return CAP_INTERNAL_ADAPTED_LAYERS( cat, a, b, SetOfObjectsOfCategory( cat ) );
end : CategoryFilter := IsHomFiniteLinearCategory );

##
AddDerivationToCAP( RadicalAdaptedBasisOfExternalHom,
                    "Concatenate radical layers in increasing degree",
                    [ [ RadicalLayersOfExternalHom, 1 ] ],
  function( cat, a, b )
    return Concatenation( RadicalLayersOfExternalHom( cat, a, b ) );
end );

# Bulk clients can retain this converter for the lifetime of a table,
# even when the category deliberately disables operation caching.
BindGlobal( "CAP_INTERNAL_RADICAL_BASIS_CONVERTER", function( cat, basis )
    local inverse;

    if IsEmpty( basis ) then
        return f -> [ ];
    fi;
    inverse := List( basis, g -> CoefficientsOfMorphism( cat, g ) )^-1;
    return f -> CoefficientsOfMorphism( cat, f ) * inverse;
end );

CAP_INTERNAL_ADD_REPLACEMENTS_FOR_METHOD_RECORD( rec(
    CAP_INTERNAL_RADICAL_BASIS_CONVERTER := [ [ "CoefficientsOfMorphism", 3 ] ],
) );

##
AddDerivationToCAP( CoefficientsOfMorphismInRadicalAdaptedBasis,
                    "Invert the radical-adapted change of basis once per Hom",
                    [ [ RadicalAdaptedBasisOfExternalHom, 1 ], [ CoefficientsOfMorphism, 3 ] ],
  function( cat, f )
    local a, b, cache, hit, convert;

    a := Source( f );
    b := Range( f );
    cache := GET_METHOD_CACHE( cat, "RadicalAdaptedBasisInverse", 2 );
    hit := CacheValue( cache, [ a, b ] );
    if not IsEmpty( hit ) then
        return hit[1]( f );
    fi;
    convert := CAP_INTERNAL_RADICAL_BASIS_CONVERTER( cat, RadicalAdaptedBasisOfExternalHom( cat, a, b ) );
    SetCacheValue( cache, [ a, b ], convert );
    return convert( f );
end : CategoryFilter := cat -> CAP_INTERNAL_RADICAL_FIELD( cat ) <> fail );

##
AddDerivationToCAP( RadicalDegreeOfMorphism,
                    "Find the first nonzero block of radical-adapted coordinates",
                    [ [ CoefficientsOfMorphismInRadicalAdaptedBasis, 1 ], [ RadicalLayersOfExternalHom, 1 ] ],
  function( cat, f )
    local pos, layers, i;

    pos := PositionProperty( CoefficientsOfMorphismInRadicalAdaptedBasis( cat, f ), c -> not IsZero( c ) );
    if pos = fail then
        return infinity;
    fi;
    layers := RadicalLayersOfExternalHom( cat, Source( f ), Range( f ) );
    for i in [ 1 .. Length( layers ) ] do
        if pos <= Length( layers[i] ) then
            return i - 1;
        fi;
        pos := pos - Length( layers[i] );
    od;
    Error( "inconsistent radical layer dimensions" );
end );


# Rows are images of the chosen irreducible basis. In diagram order
# an endomorphism at the source acts before f and one at the range after f.
BindGlobal( "CAP_INTERNAL_IRREDUCIBLE_ACTION_MATRICES", function( cat, basis, ends, at_source, coordinates )
    local action;

    if at_source then
        action := { e, f } -> PreCompose( cat, e, f );
    else
        action := { e, f } -> PreCompose( cat, f, e );
    fi;
    return List( ends, e -> List( basis, f ->
        coordinates( action( e, f ) ) ) );
end );

# Choose a basis over the acting division algebra from a ground-field
# basis. The indices also identify the incoming factors of a valued mesh.
BindGlobal( "CAP_INTERNAL_INDEPENDENT_ORBIT_INDICES", function( matrices )
    local d, selected, rows, i, new;

    d := Length( matrices[1] );
    selected := [ ];
    rows := [ ];
    for i in [ 1 .. d ] do
        new := BaseMat( Concatenation( rows, List( matrices, M -> M[i] ) ) );
        if Length( new ) > Length( rows ) then
            Add( selected, i );
            rows := new;
            if Length( rows ) = d then
                break;
            fi;
        fi;
    od;
    if Length( rows ) <> d then
        Error( "the action orbits do not span the irreducible space" );
    fi;
    return selected;
end );

BindGlobal( "CAP_INTERNAL_ALMOST_SPLIT_COMPONENTS", function( cat, a, right, representatives )
    local components;

    if not IsIndecomposableObject( cat, a ) then
        Error( "expected an indecomposable object" );
    fi;
    components := function( x )
        local basis, ends, matrices;

        if right then
            basis := BasisOfIrreducibleMorphisms( cat, x, a );
        else
            basis := BasisOfIrreducibleMorphisms( cat, a, x );
        fi;
        if IsEmpty( basis ) then
            return [ ];
        fi;

        # In the nonsplit case one copy of x contributes an entire
        # orbit under End(x)/rad. Retain one generator per independent orbit.
        ends := BasisOfExternalHom( cat, x, x );
        if Length( ends ) - Length( BasisOfRadicalOfExternalHom( cat, x, x ) ) = 1 then
            return basis;
        fi;
        matrices := CAP_INTERNAL_IRREDUCIBLE_ACTION_MATRICES( cat, basis, ends, right,
            f -> CoefficientsOfMorphismModuloRadicalSquare( cat, f ) );
        return basis{CAP_INTERNAL_INDEPENDENT_ORBIT_INDICES( matrices )};
    end;
    return Concatenation( List( representatives, components ) );
end );

CAP_INTERNAL_ADD_REPLACEMENTS_FOR_METHOD_RECORD( rec(
    CAP_INTERNAL_ALMOST_SPLIT_COMPONENTS := [
        [ "IsIndecomposableObject", 1 ],
        [ "BasisOfExternalHom", 1 ], [ "BasisOfRadicalOfExternalHom", 1 ],
        [ "BasisOfIrreducibleMorphisms", 2 ], [ "PreCompose", 2 ],
        [ "CoefficientsOfMorphismModuloRadicalSquare", 1 ] ],
) );

# Retain a path independent of certification for categories in which
# certification itself needs almost split morphisms.
BindGlobal( "CAP_INTERNAL_AR_COMPONENTS_FROM_GENERATORS", function( cat, a, right )
    local representatives, x;

    representatives := [ ];
    for x in AdditiveGenerators( cat ) do
        if IsIndecomposableObject( cat, x ) and ForAll( representatives, y ->
            Length( BasisOfExternalHom( cat, x, y ) ) = Length( BasisOfRadicalOfExternalHom( cat, x, y ) ) ) then
            Add( representatives, x );
        fi;
    od;

    return CAP_INTERNAL_ALMOST_SPLIT_COMPONENTS( cat, a, right, representatives );
end );

CAP_INTERNAL_ADD_REPLACEMENTS_FOR_METHOD_RECORD( rec(
    CAP_INTERNAL_AR_COMPONENTS_FROM_GENERATORS := [
        [ "AdditiveGenerators", 1 ], [ "IsIndecomposableObject", 2 ],
        [ "BasisOfExternalHom", 2 ], [ "BasisOfRadicalOfExternalHom", 2 ],
        [ "BasisOfIrreducibleMorphisms", 2 ], [ "PreCompose", 2 ],
        [ "CoefficientsOfMorphismModuloRadicalSquare", 1 ] ],
) );

AddDerivationToCAP( ComponentsOfMinimalRightAlmostSplitMorphism,
    "Choose independent right almost split components using CertifiedAdditiveGenerators",
    [ [ CertifiedAdditiveGenerators, 1 ], [ IsIndecomposableObject, 1 ],
      [ BasisOfExternalHom, 1 ], [ BasisOfRadicalOfExternalHom, 1 ],
      [ BasisOfIrreducibleMorphisms, 2 ], [ PreCompose, 2 ],
      [ CoefficientsOfMorphismModuloRadicalSquare, 1 ] ],
  function( cat, a )
    return CAP_INTERNAL_ALMOST_SPLIT_COMPONENTS( cat, a, true, CertifiedAdditiveGenerators( cat ) );
end : CategoryFilter := cat -> HasIsKrullSchmidtCategory( cat ) and IsKrullSchmidtCategory( cat )
          and CAP_INTERNAL_RADICAL_FIELD( cat ) <> fail );

AddDerivationToCAP( ComponentsOfMinimalRightAlmostSplitMorphism,
    "Choose independent right almost split components using AdditiveGenerators",
    [ [ AdditiveGenerators, 1 ], [ IsIndecomposableObject, 2 ],
      [ BasisOfExternalHom, 2 ], [ BasisOfRadicalOfExternalHom, 2 ],
      [ BasisOfIrreducibleMorphisms, 2 ], [ PreCompose, 2 ],
      [ CoefficientsOfMorphismModuloRadicalSquare, 1 ] ],
  function( cat, a )
    return CAP_INTERNAL_AR_COMPONENTS_FROM_GENERATORS( cat, a, true );
end : CategoryFilter := cat -> HasIsKrullSchmidtCategory( cat ) and IsKrullSchmidtCategory( cat )
          and CAP_INTERNAL_RADICAL_FIELD( cat ) <> fail );

AddDerivationToCAP( MinimalRightAlmostSplitMorphism,
    "Assemble a minimal right almost split morphism from its components",
    [ [ ComponentsOfMinimalRightAlmostSplitMorphism, 1 ], [ UniversalMorphismFromDirectSum, 1 ] ],
  function( cat, a )
    local maps;

    maps := ComponentsOfMinimalRightAlmostSplitMorphism( cat, a );
    return UniversalMorphismFromDirectSum( cat, List( maps, Source ), a, maps );
end );

AddDerivationToCAP( ComponentsOfMinimalLeftAlmostSplitMorphism,
    "Choose independent left almost split components using CertifiedAdditiveGenerators",
    [ [ CertifiedAdditiveGenerators, 1 ], [ IsIndecomposableObject, 1 ],
      [ BasisOfExternalHom, 1 ], [ BasisOfRadicalOfExternalHom, 1 ],
      [ BasisOfIrreducibleMorphisms, 2 ], [ PreCompose, 2 ],
      [ CoefficientsOfMorphismModuloRadicalSquare, 1 ] ],
  function( cat, a )
    return CAP_INTERNAL_ALMOST_SPLIT_COMPONENTS( cat, a, false, CertifiedAdditiveGenerators( cat ) );
end : CategoryFilter := cat -> HasIsKrullSchmidtCategory( cat ) and IsKrullSchmidtCategory( cat )
          and CAP_INTERNAL_RADICAL_FIELD( cat ) <> fail );

AddDerivationToCAP( ComponentsOfMinimalLeftAlmostSplitMorphism,
    "Choose independent left almost split components using AdditiveGenerators",
    [ [ AdditiveGenerators, 1 ], [ IsIndecomposableObject, 2 ],
      [ BasisOfExternalHom, 2 ], [ BasisOfRadicalOfExternalHom, 2 ],
      [ BasisOfIrreducibleMorphisms, 2 ], [ PreCompose, 2 ],
      [ CoefficientsOfMorphismModuloRadicalSquare, 1 ] ],
  function( cat, a )
    return CAP_INTERNAL_AR_COMPONENTS_FROM_GENERATORS( cat, a, false );
end : CategoryFilter := cat -> HasIsKrullSchmidtCategory( cat ) and IsKrullSchmidtCategory( cat )
          and CAP_INTERNAL_RADICAL_FIELD( cat ) <> fail );

AddDerivationToCAP( MinimalLeftAlmostSplitMorphism,
    "Assemble a minimal left almost split morphism from its components",
    [ [ ComponentsOfMinimalLeftAlmostSplitMorphism, 1 ], [ UniversalMorphismIntoDirectSum, 1 ] ],
  function( cat, a )
    local maps;

    maps := ComponentsOfMinimalLeftAlmostSplitMorphism( cat, a );
    return UniversalMorphismIntoDirectSum( cat, List( maps, Range ), a, maps );
end );

##
AddDerivationToCAP( AlmostSplitSequenceEndingInOrFail,
                    "Complete a minimal right almost split morphism to a short exact sequence",
                    [ [ MinimalRightAlmostSplitMorphism, 1 ], [ IsEpimorphism, 1 ], [ KernelEmbedding, 1 ] ],

  function( cat, a )
    local f;

    f := MinimalRightAlmostSplitMorphism( cat, a );
    if not IsEpimorphism( cat, f ) then
        return fail;
    fi;
    return [ KernelEmbedding( cat, f ), f ];

end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( AlmostSplitSequenceStartingInOrFail,
                    "Complete a minimal left almost split morphism to a short exact sequence",
                    [ [ MinimalLeftAlmostSplitMorphism, 1 ], [ IsMonomorphism, 1 ], [ CokernelProjection, 1 ] ],

  function( cat, a )
    local f;

    f := MinimalLeftAlmostSplitMorphism( cat, a );
    if not IsMonomorphism( cat, f ) then
        return fail;
    fi;
    return [ f, CokernelProjection( cat, f ) ];

end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( AuslanderReitenTranslateOrFail,
                    "Take the first object of the almost split sequence ending in the given object",
                    [ [ AlmostSplitSequenceEndingInOrFail, 1 ] ],

  function( cat, a )
    local pair;

    pair := AlmostSplitSequenceEndingInOrFail( cat, a );
    if pair = fail then
        return fail;
    fi;
    return Source( pair[1] );

end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( InverseAuslanderReitenTranslateOrFail,
                    "Take the last object of the almost split sequence starting in the given object",
                    [ [ AlmostSplitSequenceStartingInOrFail, 1 ] ],

  function( cat, a )
    local pair;

    pair := AlmostSplitSequenceStartingInOrFail( cat, a );
    if pair = fail then
        return fail;
    fi;
    return Range( pair[2] );

end : CategoryFilter := IsAbelianCategory );

##
AddDerivationToCAP( AuslanderReitenPredecessors,
                    "Decompose the source of a minimal right almost split morphism",
                    [ [ MinimalRightAlmostSplitMorphism, 1 ], [ IndecomposableSummandsOfObject, 1 ] ],

  function( cat, a )

    return IndecomposableSummandsOfObject( cat, Source( MinimalRightAlmostSplitMorphism( cat, a ) ) );

end : CategoryFilter := IsKrullSchmidtCategory );

##
AddDerivationToCAP( AuslanderReitenSuccessors,
                    "Decompose the range of a minimal left almost split morphism",
                    [ [ MinimalLeftAlmostSplitMorphism, 1 ], [ IndecomposableSummandsOfObject, 1 ] ],

  function( cat, a )

    return IndecomposableSummandsOfObject( cat, Range( MinimalLeftAlmostSplitMorphism( cat, a ) ) );

end : CategoryFilter := IsKrullSchmidtCategory );

# Between indecomposables the non-isomorphisms form the radical subspace.
# Hence some basis vector is invertible exactly when the objects are isomorphic.
BindGlobal( "CAP_INTERNAL_AR_CLOSURE", function( seeds, limit, neighbours, isomorphic )
    local known, cursor, pending, x;

    if limit <> infinity and not ( IsInt( limit ) and limit >= 0 ) then
        Error( "the bound must be a nonnegative integer or infinity" );
    fi;
    known := [ ];
    cursor := 1;
    pending := seeds;
    while true do
        for x in pending do
            if ForAll( known, y -> not IsIdenticalObj( x, y ) and not isomorphic( x, y ) ) then
                if Length( known ) = limit then
                    return fail;
                fi;
                Add( known, x );
            fi;
        od;
        if cursor > Length( known ) then
            return known;
        fi;
        pending := neighbours( known[cursor] );
        cursor := cursor + 1;
    od;
end );

##
AddDerivationToCAP( AuslanderReitenPredecessorClosureOrFail,
                    "Traverse predecessors up to isomorphism",
                    [ [ AuslanderReitenPredecessors, 2 ], [ BasisOfExternalHom, 2 ], [ IsIsomorphism, 4 ] ],

  function( cat, seeds, limit )

    return CAP_INTERNAL_AR_CLOSURE( seeds, limit, x -> AuslanderReitenPredecessors( cat, x ),
        { x, y } -> ForAny( BasisOfExternalHom( cat, x, y ), f -> IsIsomorphism( cat, f ) ) );

end : CategoryFilter := IsHomFiniteLinearCategory and IsKrullSchmidtCategory );

##
AddDerivationToCAP( AuslanderReitenSuccessorClosureOrFail,
                    "Traverse successors up to isomorphism",
                    [ [ AuslanderReitenSuccessors, 2 ], [ BasisOfExternalHom, 2 ], [ IsIsomorphism, 4 ] ],

  function( cat, seeds, limit )

    return CAP_INTERNAL_AR_CLOSURE( seeds, limit, x -> AuslanderReitenSuccessors( cat, x ),
        { x, y } -> ForAny( BasisOfExternalHom( cat, x, y ), f -> IsIsomorphism( cat, f ) ) );

end : CategoryFilter := IsHomFiniteLinearCategory and IsKrullSchmidtCategory );

##
AddDerivationToCAP( IndecomposablesFromInjectivesOrFail,
                    "Start predecessor discovery at the indecomposable injectives",
                    [ [ AuslanderReitenPredecessorClosureOrFail, 1 ], [ IndecomposableInjectiveObjects, 1 ] ],

  function( cat, limit )

    return AuslanderReitenPredecessorClosureOrFail( cat, IndecomposableInjectiveObjects( cat ), limit );

end : CategoryFilter := IsAbelianCategory and IsKrullSchmidtCategory );

##
AddDerivationToCAP( IndecomposablesFromProjectivesOrFail,
                    "Start successor discovery at the indecomposable projectives",
                    [ [ AuslanderReitenSuccessorClosureOrFail, 1 ], [ IndecomposableProjectiveObjects, 1 ] ],

  function( cat, limit )

    return AuslanderReitenSuccessorClosureOrFail( cat, IndecomposableProjectiveObjects( cat ), limit );

end : CategoryFilter := IsAbelianCategory and IsKrullSchmidtCategory );

# Use only the given full subcategory. Ambient radical powers can factor
# through omitted objects and would make a completeness test circular.
BindGlobal( "CAP_INTERNAL_RADICAL_LAYERS", function( cat, objects )
    local radical, current, layers, indices, advance, next;

    indices := [ 1 .. Length( objects ) ];
    radical := List( objects, x -> List( objects, y -> BasisOfRadicalOfExternalHom( cat, x, y ) ) );
    current := radical;
    layers := [ Concatenation( Concatenation( current ) ) ];
    advance := function( i, j )
        local products, rows, basis;
        if IsEmpty( current[i][j] ) then
            return [ ];
        fi;
        products := Concatenation( List( indices, k -> Concatenation( List( current[i][k],
            f -> List( radical[k][j], g -> PreCompose( cat, f, g ) ) ) ) ) );
        if IsEmpty( products ) then
            return [ ];
        fi;
        rows := BaseMat( List( products, f -> CoefficientsOfMorphism( cat, f ) ) );
        basis := BasisOfExternalHom( cat, objects[i], objects[j] );
        return List( rows, row -> LinearCombinationOfMorphisms( cat, objects[i], row, basis, objects[j] ) );
    end;
    while not IsEmpty( Last( layers ) ) do
        current := List( indices, i -> List( indices, j -> advance( i, j ) ) );
        next := Concatenation( Concatenation( current ) );
        if Length( next ) >= Length( Last( layers ) ) then
            Error( "the radical powers did not strictly decrease" );
        fi;
        Add( layers, next );
    od;
    return layers;
end );

CAP_INTERNAL_ADD_REPLACEMENTS_FOR_METHOD_RECORD( rec(
    CAP_INTERNAL_RADICAL_LAYERS := [
        [ "BasisOfRadicalOfExternalHom", 1 ], [ "PreCompose", 1 ],
        [ "CoefficientsOfMorphism", 1 ], [ "BasisOfExternalHom", 1 ],
        [ "LinearCombinationOfMorphisms", 1 ] ],
) );

##
AddDerivationToCAP( RadicalNilpotencyCertificate,
                    "Multiply radical blocks inside the supplied full subcategory",
                    [ [ BasisOfRadicalOfExternalHom, 1 ], [ PreCompose, 1 ],
                      [ CoefficientsOfMorphism, 1 ], [ BasisOfExternalHom, 1 ],
                      [ LinearCombinationOfMorphisms, 1 ] ],

  function( cat, objects )

    return CAP_INTERNAL_RADICAL_LAYERS( cat, objects );

end : CategoryFilter := IsHomFiniteLinearCategory );

##
AddDerivationToCAP( IsValidRadicalNilpotencyCertificate,
                    "Check the initial radical and successive product spans independently",
                    [ [ BasisOfRadicalOfExternalHom, 4 ], [ IsEqualForObjects, 12 ],
                      [ CoefficientsOfMorphism, 4 ], [ PreCompose, 8 ] ],

  function( cat, objects, witness )
    local index, blocks, radical, expected, row, given, i, j, t, rows, basis, products;

    if IsEmpty( witness ) or not IsEmpty( Last( witness ) ) then
        return false;
    fi;
    index := x -> PositionProperty( objects, y -> IsEqualForObjects( cat, x, y ) );
    blocks := function( maps )
        local result, f, s, r;
        result := List( objects, x -> List( objects, y -> [ ] ) );
        for f in maps do
            s := index( Source( f ) );
            r := index( Range( f ) );
            if s = fail or r = fail then
                return fail;
            fi;
            Add( result[s][r], CoefficientsOfMorphism( cat, f ) );
        od;
        return result;
    end;
    radical := Concatenation( List( objects, x -> Concatenation( List( objects,
        y -> BasisOfRadicalOfExternalHom( cat, x, y ) ) ) ) );
    expected := blocks( radical );
    for i in [ 1 .. Length( witness ) ] do
        row := witness[i];
        if i < Length( witness ) and IsEmpty( row ) then
            return false;
        fi;
        given := blocks( row );
        if given = fail then
            return false;
        fi;
        for j in [ 1 .. Length( objects ) ] do
            for t in [ 1 .. Length( objects ) ] do
                rows := expected[j][t];
                basis := given[j][t];
                if IsEmpty( rows ) or IsEmpty( rows[1] ) then
                    if not IsEmpty( basis ) then
                        return false;
                    fi;
                elif RankMat( rows ) <> Length( basis ) or
                     ( not IsEmpty( basis ) and ( RankMat( basis ) <> Length( basis ) or
                       RankMat( Concatenation( rows, basis ) ) <> Length( basis ) ) ) then
                    return false;
                fi;
            od;
        od;
        products := Concatenation( List( row, f -> List( Filtered( radical,
            g -> IsEqualForObjects( cat, Range( f ), Source( g ) ) ), g -> PreCompose( cat, f, g ) ) ) );
        expected := blocks( products );
    od;
    return true;
end : CategoryFilter := IsHomFiniteLinearCategory );

# For indecomposables the non-isomorphisms form a linear subspace.
# Search a Hom basis and retain an actual isomorphism as witness.
BindGlobal( "CAP_INTERNAL_AR_MATCH", function( objects, x, find )
    local y, f;
    for y in objects do
        f := find( x, y );
        if f <> fail then
            return f;
        fi;
    od;
    return fail;
end );

BindGlobal( "CAP_INTERNAL_AR_TRANSVERSAL", function( objects, indecomposable, match )
    return ForAll( objects, indecomposable ) and
        ForAll( [ 1 .. Length( objects ) ], i ->
            match( objects{[ 1 .. i - 1 ]}, objects[i] ) = fail );
end );

##
AddDerivationToCAP( CompletenessCertificateFromInjectivesOrFail,
                    "Match injectives and predecessors and witness radical nilpotency",
                    [ [ IndecomposableInjectiveObjects, 1 ], [ AuslanderReitenPredecessors, 2 ],
                      [ IsIndecomposableObject, 2 ], [ BasisOfExternalHom, 4 ], [ IsIsomorphism, 8 ],
                      [ RadicalNilpotencyCertificate, 1 ] ],

  function( cat, objects )
    local match, seeds, neighbours;

    match := { candidates, x } -> CAP_INTERNAL_AR_MATCH( candidates, x, { a, b } ->
        First( BasisOfExternalHom( cat, a, b ), f -> IsIsomorphism( cat, f ) ) );
    if not CAP_INTERNAL_AR_TRANSVERSAL( objects, x -> IsIndecomposableObject( cat, x ), match ) then
        return fail;
    fi;
    seeds := List( IndecomposableInjectiveObjects( cat ), x -> match( objects, x ) );
    if fail in seeds then
        return fail;
    fi;
    neighbours := List( Concatenation( List( objects, x -> AuslanderReitenPredecessors( cat, x ) ) ), x -> match( objects, x ) );
    if fail in neighbours then
        return fail;
    fi;
    return Concatenation( [ seeds, neighbours ], RadicalNilpotencyCertificate( cat, objects ) );

end : CategoryFilter := IsAbelianCategoryWithEnoughInjectives and IsHomFiniteLinearCategory and IsCategoryWithRightAlmostSplitMorphisms );

##
AddDerivationToCAP( CompletenessCertificateFromProjectivesOrFail,
                    "Match projectives and successors and witness radical nilpotency",
                    [ [ IndecomposableProjectiveObjects, 1 ], [ AuslanderReitenSuccessors, 2 ],
                      [ IsIndecomposableObject, 2 ], [ BasisOfExternalHom, 4 ], [ IsIsomorphism, 8 ],
                      [ RadicalNilpotencyCertificate, 1 ] ],

  function( cat, objects )
    local match, seeds, neighbours;

    match := { candidates, x } -> CAP_INTERNAL_AR_MATCH( candidates, x, { a, b } ->
        First( BasisOfExternalHom( cat, b, a ), f -> IsIsomorphism( cat, f ) ) );
    if not CAP_INTERNAL_AR_TRANSVERSAL( objects, x -> IsIndecomposableObject( cat, x ), match ) then
        return fail;
    fi;
    seeds := List( IndecomposableProjectiveObjects( cat ), x -> match( objects, x ) );
    if fail in seeds then
        return fail;
    fi;
    neighbours := List( Concatenation( List( objects, x -> AuslanderReitenSuccessors( cat, x ) ) ), x -> match( objects, x ) );
    if fail in neighbours then
        return fail;
    fi;
    return Concatenation( [ seeds, neighbours ], RadicalNilpotencyCertificate( cat, objects ) );

end : CategoryFilter := IsAbelianCategoryWithEnoughProjectives and IsHomFiniteLinearCategory and IsCategoryWithLeftAlmostSplitMorphisms );

##
AddDerivationToCAP( IsValidCompletenessCertificateFromInjectives,
                    "Verify all injective and predecessors witnesses and the radical layers",
                    [ [ IndecomposableInjectiveObjects, 1 ], [ AuslanderReitenPredecessors, 2 ],
                      [ IsIndecomposableObject, 2 ], [ BasisOfExternalHom, 4 ], [ IsIsomorphism, 12 ],
                      [ IsEqualForObjects, 12 ], [ IsValidRadicalNilpotencyCertificate, 1 ] ],

  function( cat, objects, witness )
    local match, valid, neighbours;

    match := { candidates, x } -> CAP_INTERNAL_AR_MATCH( candidates, x, { a, b } ->
        First( BasisOfExternalHom( cat, a, b ), f -> IsIsomorphism( cat, f ) ) );
    if Length( witness ) < 3 or
       not CAP_INTERNAL_AR_TRANSVERSAL( objects, x -> IsIndecomposableObject( cat, x ), match ) then
        return false;
    fi;
    valid := { required, maps } -> Length( required ) = Length( maps ) and
        ForAll( [ 1 .. Length( maps ) ], i ->
            IsEqualForObjects( cat, Source( maps[i] ), required[i] ) and
            ForAny( objects, x -> IsEqualForObjects( cat, Range( maps[i] ), x ) ) and
            IsIsomorphism( cat, maps[i] ) );
    if not valid( IndecomposableInjectiveObjects( cat ), witness[1] ) then
        return false;
    fi;
    neighbours := Concatenation( List( objects, x -> AuslanderReitenPredecessors( cat, x ) ) );
    return valid( neighbours, witness[2] ) and
        IsValidRadicalNilpotencyCertificate( cat, objects, witness{[ 3 .. Length( witness ) ]} );

end : CategoryFilter := IsAbelianCategoryWithEnoughInjectives and IsHomFiniteLinearCategory and IsCategoryWithRightAlmostSplitMorphisms );

##
AddDerivationToCAP( IsValidCompletenessCertificateFromProjectives,
                    "Verify all projective and successors witnesses and the radical layers",
                    [ [ IndecomposableProjectiveObjects, 1 ], [ AuslanderReitenSuccessors, 2 ],
                      [ IsIndecomposableObject, 2 ], [ BasisOfExternalHom, 4 ], [ IsIsomorphism, 12 ],
                      [ IsEqualForObjects, 12 ], [ IsValidRadicalNilpotencyCertificate, 1 ] ],

  function( cat, objects, witness )
    local match, valid, neighbours;

    match := { candidates, x } -> CAP_INTERNAL_AR_MATCH( candidates, x, { a, b } ->
        First( BasisOfExternalHom( cat, a, b ), f -> IsIsomorphism( cat, f ) ) );
    if Length( witness ) < 3 or
       not CAP_INTERNAL_AR_TRANSVERSAL( objects, x -> IsIndecomposableObject( cat, x ), match ) then
        return false;
    fi;
    valid := { required, maps } -> Length( required ) = Length( maps ) and
        ForAll( [ 1 .. Length( maps ) ], i ->
            IsEqualForObjects( cat, Range( maps[i] ), required[i] ) and
            ForAny( objects, x -> IsEqualForObjects( cat, Source( maps[i] ), x ) ) and
            IsIsomorphism( cat, maps[i] ) );
    if not valid( IndecomposableProjectiveObjects( cat ), witness[1] ) then
        return false;
    fi;
    neighbours := Concatenation( List( objects, x -> AuslanderReitenSuccessors( cat, x ) ) );
    return valid( neighbours, witness[2] ) and
        IsValidRadicalNilpotencyCertificate( cat, objects, witness{[ 3 .. Length( witness ) ]} );

end : CategoryFilter := IsAbelianCategoryWithEnoughProjectives and IsHomFiniteLinearCategory and IsCategoryWithLeftAlmostSplitMorphisms );

##
AddDerivationToCAP( CertifiedAdditiveGeneratorsOrFail,
                    "Discover and certify the additive generators starting at the indecomposable injectives",
                    [ [ IndecomposablesFromInjectivesOrFail, 1 ],
                      [ CompletenessCertificateFromInjectivesOrFail, 1 ],
                      [ IsValidCompletenessCertificateFromInjectives, 1 ] ],

  function( cat, limit )
    local objects, witness;

    objects := IndecomposablesFromInjectivesOrFail( cat, limit );
    if objects = fail then
        return fail;
    fi;
    witness := CompletenessCertificateFromInjectivesOrFail( cat, objects );
    if witness = fail or not IsValidCompletenessCertificateFromInjectives( cat, objects, witness ) then
        return fail;
    fi;
    return objects;

end : CategoryFilter := IsAbelianCategoryWithEnoughInjectives and IsKrullSchmidtCategory );

##
AddDerivationToCAP( CertifiedAdditiveGeneratorsOrFail,
                    "Discover and certify the additive generators starting at the indecomposable projectives",
                    [ [ IndecomposablesFromProjectivesOrFail, 1 ],
                      [ CompletenessCertificateFromProjectivesOrFail, 1 ],
                      [ IsValidCompletenessCertificateFromProjectives, 1 ] ],

  function( cat, limit )
    local objects, witness;

    objects := IndecomposablesFromProjectivesOrFail( cat, limit );
    if objects = fail then
        return fail;
    fi;
    witness := CompletenessCertificateFromProjectivesOrFail( cat, objects );
    if witness = fail or not IsValidCompletenessCertificateFromProjectives( cat, objects, witness ) then
        return fail;
    fi;
    return objects;

end : CategoryFilter := IsAbelianCategoryWithEnoughProjectives and IsKrullSchmidtCategory );

##
# By Krull-Schmidt uniqueness every indecomposable occurs up to isomorphism
# among the summands of the generators. Retain the first representative.
BindGlobal( "CAP_INTERNAL_GENERATOR_REPRESENTATIVES", function( generators, summands, isomorphic )
    local representatives, g, x;

    representatives := [ ];
    for g in generators do
        for x in summands( g ) do
            if not ForAny( representatives, y -> IsIdenticalObj( x, y ) or isomorphic( x, y ) ) then
                Add( representatives, x );
            fi;
        od;
    od;
    return representatives;
end );

##
AddDerivationToCAP( CertifiedAdditiveGenerators,
                    "Decompose additive generators and remove isomorphic duplicates",
                    [ [ AdditiveGenerators, 1 ], [ IndecomposableSummandsOfObject, 2 ],
                      [ IsIsomorphicForObjects, 2 ] ],

  function( cat )

    return CAP_INTERNAL_GENERATOR_REPRESENTATIVES( AdditiveGenerators( cat ),
        x -> IndecomposableSummandsOfObject( cat, x ),
        { x, y } -> IsIsomorphicForObjects( cat, x, y ) );

end : CategoryFilter := IsKrullSchmidtCategory );

# For indecomposables the non-isomorphisms form the radical subspace.
# If an isomorphism exists, some element of any Hom basis is invertible.
##
AddDerivationToCAP( CertifiedAdditiveGenerators,
                    "Compare indecomposable summands of additive generators using Hom bases",
                    [ [ AdditiveGenerators, 1 ], [ IndecomposableSummandsOfObject, 2 ],
                      [ BasisOfExternalHom, 2 ], [ IsIsomorphism, 4 ] ],

  function( cat )

    return CAP_INTERNAL_GENERATOR_REPRESENTATIVES( AdditiveGenerators( cat ),
        x -> IndecomposableSummandsOfObject( cat, x ),
        { x, y } -> ForAny( BasisOfExternalHom( cat, x, y ), f -> IsIsomorphism( cat, f ) ) );

end : CategoryFilter := IsKrullSchmidtCategory and IsHomFiniteLinearCategory );

# Finite type bounds the number of insertions in the closure. Every
# required object therefore has a representative. Between indecomposables
# an isomorphism exists iff a Hom basis contains one. In the full finite
# transversal the radical is nilpotent, so a nonzero map from a projective
# to an indecomposable forces a path of irreducibles to it (dually for
# injectives). Build the witness without dispatching to partial operations.
BindGlobal( "CAP_INTERNAL_CERTIFIED_AR_GENERATORS", function( seeds, neighbours, find, layers, valid )
    local objects, match, witness;

    objects := CAP_INTERNAL_AR_CLOSURE( seeds, infinity, neighbours, { x, y } -> find( x, y ) <> fail );
    match := x -> CAP_INTERNAL_AR_MATCH( objects, x, find );
    witness := [ List( seeds, match ), List( Concatenation( List( objects, neighbours ) ), match ) ];
    if fail in witness[1] or fail in witness[2] then
        Error( "the AR closure is missing a required representative" );
    fi;
    Append( witness, layers( objects ) );
    if not valid( objects, witness ) then
        Error( "the constructed AR completeness certificate is invalid" );
    fi;
    return objects;
end );

##
AddDerivationToCAP( CertifiedAdditiveGenerators,
                    "Certify the finite AR closure of the indecomposable projectives",
                    [ [ IndecomposableProjectiveObjects, 1 ], [ AuslanderReitenSuccessors, 2 ],
                      [ BasisOfExternalHom, 2 ], [ IsIsomorphism, 4 ],
                      [ RadicalNilpotencyCertificate, 2 ], [ IsValidCompletenessCertificateFromProjectives, 2 ] ],

  function( cat )

    return CAP_INTERNAL_CERTIFIED_AR_GENERATORS(
        IndecomposableProjectiveObjects( cat ),
        x -> AuslanderReitenSuccessors( cat, x ),
        { a, b } -> First( BasisOfExternalHom( cat, b, a ), f -> IsIsomorphism( cat, f ) ),
        objects -> RadicalNilpotencyCertificate( cat, objects ),
        { objects, witness } -> IsValidCompletenessCertificateFromProjectives( cat, objects, witness ) );

end : CategoryFilter := IsOfFiniteRepresentationType and IsHomFiniteLinearCategory and
                         IsAbelianCategoryWithEnoughProjectives and IsCategoryWithLeftAlmostSplitMorphisms );

##
AddDerivationToCAP( CertifiedAdditiveGenerators,
                    "Certify the finite AR closure of the indecomposable injectives",
                    [ [ IndecomposableInjectiveObjects, 1 ], [ AuslanderReitenPredecessors, 2 ],
                      [ BasisOfExternalHom, 2 ], [ IsIsomorphism, 4 ],
                      [ RadicalNilpotencyCertificate, 2 ], [ IsValidCompletenessCertificateFromInjectives, 2 ] ],

  function( cat )

    return CAP_INTERNAL_CERTIFIED_AR_GENERATORS(
        IndecomposableInjectiveObjects( cat ),
        x -> AuslanderReitenPredecessors( cat, x ),
        { a, b } -> First( BasisOfExternalHom( cat, a, b ), f -> IsIsomorphism( cat, f ) ),
        objects -> RadicalNilpotencyCertificate( cat, objects ),
        { objects, witness } -> IsValidCompletenessCertificateFromInjectives( cat, objects, witness ) );

end : CategoryFilter := IsOfFiniteRepresentationType and IsHomFiniteLinearCategory and
                         IsAbelianCategoryWithEnoughInjectives and IsCategoryWithRightAlmostSplitMorphisms );

##
AddDerivationToCAP( AdditiveGenerators,
                    "Use the certified indecomposable representatives as additive generators",
                    [ [ CertifiedAdditiveGenerators, 1 ] ],

  function( cat )

    return CertifiedAdditiveGenerators( cat );

end : CategoryFilter := IsAdditiveCategory );

## Final methods for BasisOfExternalHom & CoefficientsOfMorphism

##
AddFinalDerivationBundle( "Adding BasisOfExternalHom and CoefficientsOfMorphism using homomorphism structure",
                    [
                      [ HomomorphismStructureOnObjects, 1 ],
                      [ InterpretMorphismFromDistinguishedObjectToHomomorphismStructureAsMorphism, 2 ],
                      [ InterpretMorphismAsMorphismFromDistinguishedObjectToHomomorphismStructure, 1 ],
                      [ DistinguishedObjectOfHomomorphismStructure, 1 ],
                      [ BasisOfExternalHom, 1, RangeCategoryOfHomomorphismStructure ],
                      [ CoefficientsOfMorphism, 1, RangeCategoryOfHomomorphismStructure ],
                    ],
                    [
                      BasisOfExternalHom,
                      CoefficientsOfMorphism
                    ],
[
  BasisOfExternalHom,
  [ [ HomomorphismStructureOnObjects, 1 ],
    [ InterpretMorphismFromDistinguishedObjectToHomomorphismStructureAsMorphism, 2 ],
    [ DistinguishedObjectOfHomomorphismStructure, 1 ],
    [ BasisOfExternalHom, 1, RangeCategoryOfHomomorphismStructure ] ],
  function( cat, a, b )
    local range_cat, hom_a_b, D, B;
    
    range_cat := RangeCategoryOfHomomorphismStructure( cat );
    
    hom_a_b := HomomorphismStructureOnObjects( cat, a, b );
    
    D := DistinguishedObjectOfHomomorphismStructure( cat );
    
    B := BasisOfExternalHom( range_cat, D, hom_a_b );
    
    return List( B, m -> InterpretMorphismFromDistinguishedObjectToHomomorphismStructureAsMorphism( cat, a, b, m ) );
  
  end,
],
[
  CoefficientsOfMorphism,
  [ [ InterpretMorphismAsMorphismFromDistinguishedObjectToHomomorphismStructure, 1 ],
    [ CoefficientsOfMorphism, 1, RangeCategoryOfHomomorphismStructure ] ],
  function( cat, alpha )
    local range_cat, beta;
    
    range_cat := RangeCategoryOfHomomorphismStructure( cat );
    
    beta := InterpretMorphismAsMorphismFromDistinguishedObjectToHomomorphismStructure( cat, alpha );
    
    return CoefficientsOfMorphism( range_cat, beta );
    
  end,
] :
  CategoryGetters := rec( range_cat := RangeCategoryOfHomomorphismStructure ),
  CategoryFilter :=
    function( cat )
      local range_cat, required_methods;
      
      if not ( HasIsLinearCategoryOverCommutativeRingWithFinitelyGeneratedFreeExternalHoms( cat ) and IsLinearCategoryOverCommutativeRingWithFinitelyGeneratedFreeExternalHoms( cat ) ) then
        
        return false;
        
      fi;
      
      if not HasRangeCategoryOfHomomorphismStructure( cat ) then
        
        return false;
        
      fi;
      
      range_cat := RangeCategoryOfHomomorphismStructure( cat );
      
      if IsIdenticalObj( cat, range_cat ) then
        
        return false;
        
      fi;
      
      if not ( HasIsLinearCategoryOverCommutativeRingWithFinitelyGeneratedFreeExternalHoms( range_cat ) and IsLinearCategoryOverCommutativeRingWithFinitelyGeneratedFreeExternalHoms( range_cat ) ) then
        
        return false;
        
      fi;
      
      if not IsIdenticalObj( CommutativeSemiringOfLinearCategory( cat ), CommutativeSemiringOfLinearCategory( range_cat ) ) then
        
        return false;
        
      fi;
      
      return true;
      
  end
);

## Final methods for InitialObject

##
AddFinalDerivationBundle( "InitialObject as the empty coproduct",
                    [ [ Coproduct, 1 ],
                      [ UniversalMorphismFromCoproductWithGivenCoproduct, 1 ] ],
                    [ InitialObject,
                      UniversalMorphismFromInitialObject,
                      UniversalMorphismFromInitialObjectWithGivenInitialObject ],
[
  InitialObject,
  [ [ Coproduct, 1 ] ],
  function( cat )
    
    return Coproduct( cat, CapJitTypedExpression( [ ], cat -> CapJitDataTypeOfListOf( CapJitDataTypeOfObjectOfCategory( cat ) ) ) );
    
  end
],
[
  UniversalMorphismFromInitialObjectWithGivenInitialObject,
  [ [ UniversalMorphismFromCoproductWithGivenCoproduct, 1 ] ],
  function( cat, target, initial_object )
    
    return UniversalMorphismFromCoproductWithGivenCoproduct( cat,
                   CapJitTypedExpression( [ ], cat -> CapJitDataTypeOfListOf( CapJitDataTypeOfObjectOfCategory( cat ) ) ),
                   target,
                   CapJitTypedExpression( [ ], cat -> CapJitDataTypeOfListOf( CapJitDataTypeOfMorphismOfCategory( cat ) ) ),
                   initial_object );
    
end
] : CategoryFilter := cat -> IsBound( cat!.supports_empty_limits ) and cat!.supports_empty_limits = true );

## Final methods for TerminalObject

##
AddFinalDerivationBundle( "TerminalObject as the empty direct product",
                    [ [ DirectProduct, 1 ],
                      [ UniversalMorphismIntoDirectProductWithGivenDirectProduct, 1 ] ],
                    [ TerminalObject,
                      UniversalMorphismIntoTerminalObject,
                      UniversalMorphismIntoTerminalObjectWithGivenTerminalObject ],
[
  TerminalObject,
  [ [ DirectProduct, 1 ] ],
  function( cat )
    
    return DirectProduct( cat, CapJitTypedExpression( [ ], cat -> CapJitDataTypeOfListOf( CapJitDataTypeOfObjectOfCategory( cat ) ) ) );
    
  end
],
[
  UniversalMorphismIntoTerminalObjectWithGivenTerminalObject,
  [ [ UniversalMorphismIntoDirectProductWithGivenDirectProduct, 1 ] ],
  function( cat, source, terminal_object )
    
    return UniversalMorphismIntoDirectProductWithGivenDirectProduct( cat,
                   CapJitTypedExpression( [ ], cat -> CapJitDataTypeOfListOf( CapJitDataTypeOfObjectOfCategory( cat ) ) ),
                   source,
                   CapJitTypedExpression( [ ], cat -> CapJitDataTypeOfListOf( CapJitDataTypeOfMorphismOfCategory( cat ) ) ),
                   terminal_object );
    
  end
] : CategoryFilter := cat -> IsBound( cat!.supports_empty_limits ) and cat!.supports_empty_limits = true );

## Final methods for ZeroObject

##
AddFinalDerivationBundle( "ZeroObject as the empty direct product",
                    [ [ DirectSum, 1 ],
                      [ UniversalMorphismFromDirectSumWithGivenDirectSum, 1 ],
                      [ UniversalMorphismIntoDirectSumWithGivenDirectSum, 1 ] ],
                    [ ZeroObject,
                      UniversalMorphismFromZeroObject,
                      UniversalMorphismFromZeroObjectWithGivenZeroObject,
                      UniversalMorphismIntoZeroObject,
                      UniversalMorphismIntoZeroObjectWithGivenZeroObject ],
[
  ZeroObject,
  [ [ DirectSum, 1 ] ],
  function( cat )
    
    return DirectSum( cat, CapJitTypedExpression( [ ], cat -> CapJitDataTypeOfListOf( CapJitDataTypeOfObjectOfCategory( cat ) ) ) );
    
  end
],
[
  UniversalMorphismFromZeroObjectWithGivenZeroObject,
  [ [ UniversalMorphismFromDirectSumWithGivenDirectSum, 1 ] ],
  function( cat, target, zero_object )
    
    return UniversalMorphismFromDirectSumWithGivenDirectSum( cat,
                   CapJitTypedExpression( [ ], cat -> CapJitDataTypeOfListOf( CapJitDataTypeOfObjectOfCategory( cat ) ) ),
                   target,
                   CapJitTypedExpression( [ ], cat -> CapJitDataTypeOfListOf( CapJitDataTypeOfMorphismOfCategory( cat ) ) ),
                   zero_object );
    
  end
],
[
  UniversalMorphismIntoZeroObjectWithGivenZeroObject,
  [ [ UniversalMorphismIntoDirectSumWithGivenDirectSum, 1 ] ],
  function( cat, source, zero_object )
    
    return UniversalMorphismIntoDirectSumWithGivenDirectSum( cat,
                   CapJitTypedExpression( [ ], cat -> CapJitDataTypeOfListOf( CapJitDataTypeOfObjectOfCategory( cat ) ) ),
                   source,
                   CapJitTypedExpression( [ ], cat -> CapJitDataTypeOfListOf( CapJitDataTypeOfMorphismOfCategory( cat ) ) ),
                   zero_object );
    
  end
] : CategoryFilter := cat -> IsBound( cat!.supports_empty_limits ) and cat!.supports_empty_limits = true );

## Final methods for CoequalizerOfIdentityAndAutomorphisms

##
AddFinalDerivationBundle( "CoequalizerOfIdentityAndAutomorphisms from Coequalizer",
                    [ [ IdentityMorphism, 2 ],
                      [ Coequalizer, 1 ],
                      [ ProjectionOntoCoequalizerWithGivenCoequalizer, 1 ],
                      [ UniversalMorphismFromCoequalizerWithGivenCoequalizer, 1 ] ],
                    [ CoequalizerOfIdentityAndAutomorphisms,
                      ProjectionOntoCoequalizerOfIdentityAndAutomorphisms,
                      ProjectionOntoCoequalizerOfIdentityAndAutomorphismsWithGivenCoequalizer,
                      UniversalMorphismFromCoequalizerOfIdentityAndAutomorphisms,
                      UniversalMorphismFromCoequalizerOfIdentityAndAutomorphismsWithGivenCoequalizer,
                      IsomorphismFromCoequalizerOfIdentityAndAutomorphismsToCoequalizer,
                      IsomorphismFromCoequalizerToCoequalizerOfIdentityAndAutomorphisms ],
[
  CoequalizerOfIdentityAndAutomorphisms,
  [ [ IdentityMorphism, 1 ],
    [ Coequalizer, 1 ] ],
  function( cat, A, automorphisms )
    local D;
    
    D := Concatenation( [ IdentityMorphism( cat, A ) ], automorphisms );
    
    return Coequalizer( cat, A, D );
    
  end
],
[
  ProjectionOntoCoequalizerOfIdentityAndAutomorphismsWithGivenCoequalizer,
  [ [ IdentityMorphism, 1 ],
    [ ProjectionOntoCoequalizerWithGivenCoequalizer, 1 ] ],
  function( cat, A, automorphisms, coequalizer )
    local D;
    
    D := Concatenation( [ IdentityMorphism( cat, A ) ], automorphisms );
    
    return ProjectionOntoCoequalizerWithGivenCoequalizer( cat, A, D, coequalizer );
    
  end
],
[
  UniversalMorphismFromCoequalizerOfIdentityAndAutomorphismsWithGivenCoequalizer,
  [ [ IdentityMorphism, 1 ],
    [ UniversalMorphismFromCoequalizerWithGivenCoequalizer, 1 ] ],
  function( cat, A, automorphisms, T, tau, coequalizer )
    local D;
    
    D := Concatenation( [ IdentityMorphism( cat, A ) ], automorphisms );
    
    return UniversalMorphismFromCoequalizerWithGivenCoequalizer( cat, A, D, T, tau, coequalizer );
    
  end
],
[
  IsomorphismFromCoequalizerOfIdentityAndAutomorphismsToCoequalizer,
  [ [ IdentityMorphism, 2 ],
    [ Coequalizer, 1 ] ],
  function( cat, A, automorphisms )
    local D;
    
    D := Concatenation( [ IdentityMorphism( cat, A ) ], automorphisms );
    
    return IdentityMorphism( cat, Coequalizer( cat, A, D ) );
    
  end
],
[
  IsomorphismFromCoequalizerToCoequalizerOfIdentityAndAutomorphisms,
  [ [ IdentityMorphism, 2 ],
    [ Coequalizer, 1 ] ],
  function( cat, A, automorphisms )
    local D;
    
    D := Concatenation( [ IdentityMorphism( cat, A ) ], automorphisms );
    
    return IdentityMorphism( cat, Coequalizer( cat, A, D ) );
    
  end
] );
