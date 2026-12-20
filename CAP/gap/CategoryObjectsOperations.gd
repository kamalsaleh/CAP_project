# SPDX-License-Identifier: GPL-2.0-or-later
# CAP: Categories, Algorithms, Programming
#
# Declarations
#
#! @Chapter Objects
##
#############################################################################


###################################
##
#! @Section Almost split morphisms and Auslander-Reiten translation

#! @Description
#! Return a minimal right almost split morphism ending in the
#! indecomposable <A>a</A>. The map is not a split epimorphism.
#! Every non-retraction into <A>a</A> factors through it.
#! The finite-type derivation uses additive generators and bases of
#! irreducible morphisms over the residue division rings.
#! @Arguments a
#! @Returns a morphism
DeclareAttribute( "MinimalRightAlmostSplitMorphism", IsCapCategoryObject );

#! @Description
#! Return a minimal left almost split morphism starting in the
#! indecomposable <A>a</A>. The map is not a split monomorphism.
#! Every non-section out of <A>a</A> factors through it.
#! The finite-type derivation uses additive generators and bases of
#! irreducible morphisms over the residue division rings.
#! @Arguments a
#! @Returns a morphism
DeclareAttribute( "MinimalLeftAlmostSplitMorphism", IsCapCategoryObject );

#! @Description
#! For an indecomposable <A>a</A> in an abelian category return
#! the almost split sequence ending in <A>a</A> as the composable pair
#! <C>[ kernel embedding, cokernel projection ]</C> in traversal order.
#! Return <K>fail</K> for a projective object.
#! @Arguments a
#! @Returns a list of two morphisms or fail
DeclareAttribute( "AlmostSplitSequenceEndingInOrFail", IsCapCategoryObject );

#! @Description
#! For an indecomposable <A>a</A> in an abelian category return
#! the almost split sequence starting in <A>a</A> as the composable pair
#! <C>[ kernel embedding, cokernel projection ]</C> in traversal order.
#! Return <K>fail</K> for an injective object.
#! @Arguments a
#! @Returns a list of two morphisms or fail
DeclareAttribute( "AlmostSplitSequenceStartingInOrFail", IsCapCategoryObject );

#! @Description
#! Return the Auslander-Reiten translate of the
#! indecomposable <A>a</A>, or <K>fail</K> if it is projective.
#! The result is the first object of the almost split sequence
#! ending in <A>a</A>, determined up to isomorphism.
#! @Arguments a
#! @Returns an object or fail
DeclareAttribute( "AuslanderReitenTranslateOrFail", IsCapCategoryObject );

#! @Description
#! Return the inverse Auslander-Reiten translate of the
#! indecomposable <A>a</A>, or <K>fail</K> if it is injective.
#! The result is the last object of the almost split sequence
#! starting in <A>a</A>, determined up to isomorphism.
#! @Arguments a
#! @Returns an object or fail
DeclareAttribute( "InverseAuslanderReitenTranslateOrFail", IsCapCategoryObject );

#! @Description
#! Return the predecessors of the indecomposable <A>a</A> with multiplicities
#! by decomposing the source of its minimal right almost split morphism.
#! This includes the projective boundary.
#! @Arguments a
#! @Returns a list of objects
DeclareAttribute( "AuslanderReitenPredecessors", IsCapCategoryObject );

#! @Description
#! Return the successors of the indecomposable <A>a</A> with multiplicities
#! by decomposing the range of its minimal left almost split morphism.
#! This includes the injective boundary.
#! @Arguments a
#! @Returns a list of objects
DeclareAttribute( "AuslanderReitenSuccessors", IsCapCategoryObject );

#! @Description
#! Compute the predecessor closure of the indecomposable objects in <A>seeds</A>
#! in breadth-first order, keeping one representative per isomorphism class.
#! Return fail if more than <A>limit</A> classes are encountered.
#! A bound of infinity can lead to nontermination.
#! @Arguments C, seeds, limit
#! @Returns a list of objects or fail
DeclareOperation( "AuslanderReitenPredecessorClosureOrFail", [ IsList, IsObject ] );

#! @Description
#! Compute the successor closure of the indecomposable objects in <A>seeds</A>
#! in breadth-first order, keeping one representative per isomorphism class.
#! Return fail if more than <A>limit</A> classes are encountered.
#! A bound of infinity can lead to nontermination.
#! @Arguments C, seeds, limit
#! @Returns a list of objects or fail
DeclareOperation( "AuslanderReitenSuccessorClosureOrFail", [ IsList, IsObject ] );

#! @Description
#! Compute the predecessor closure of the indecomposable injectives.
#! This gives all indecomposables for finite-dimensional modules when it terminates.
#! In general the result covers only objects reached by this traversal.
#! Return fail if more than <A>limit</A> classes are encountered.
#! A bound of infinity can lead to nontermination.
#! @Arguments C, limit
#! @Returns a list of objects or fail
DeclareOperation( "IndecomposablesFromInjectivesOrFail", [ IsCapCategory, IsObject ] );

#! @Description
#! Compute the successor closure of the indecomposable projectives.
#! This gives all indecomposables for finite-dimensional modules when it terminates.
#! In general the result covers only objects reached by this traversal.
#! Return fail if more than <A>limit</A> classes are encountered.
#! A bound of infinity can lead to nontermination.
#! @Arguments C, limit
#! @Returns a list of objects or fail
DeclareOperation( "IndecomposablesFromProjectivesOrFail", [ IsCapCategory, IsObject ] );

#! @Description
#! For a list of distinct objects return bases of successive powers of
#! the radical of their full subcategory, starting at power one.
#! Each row collects bases across all source and target pairs.
#! The final empty row witnesses vanishing. Its index is the nilpotency
#! index. No ambient additive generators are required.
#! @Arguments C, objects
#! @Returns a list of lists of morphisms
DeclareOperation( "RadicalNilpotencyCertificate", [ IsList ] );

#! @Description
#! Check all block spans, independence and the first vanishing power.
#! The rows may use different bases and orderings.
#! @Arguments C, objects, witness
#! @Returns a boolean
DeclareOperation( "IsValidRadicalNilpotencyCertificate", [ IsList, IsList ] );

#! @Description
#! Certify a duplicate-free list of all indecomposables using enough injectives.
#! Row one matches the indecomposable injectives, row two matches the
#! AR predecessors concatenated in list order, retaining multiplicities.
#! These are isomorphisms from each required object to a listed one.
#! The remaining rows form a radical nilpotency certificate.
#! Return fail for missing classes, duplicates or decomposable entries.
#! An omitted indecomposable would have a nonzero map to a listed
#! injective. Repeated almost split factorization would force this
#! map to factor through arbitrarily high radical powers, a contradiction.
#! @Arguments C, objects
#! @Returns a list of lists of morphisms or fail
DeclareOperation( "CompletenessCertificateFromInjectivesOrFail", [ IsList ] );

#! @Description
#! Certify a duplicate-free list of all indecomposables using enough projectives.
#! Row one matches the indecomposable projectives, row two matches the
#! AR successors concatenated in list order, retaining multiplicities.
#! These are isomorphisms from a listed object to each required one.
#! The remaining rows form a radical nilpotency certificate.
#! Return fail for missing classes, duplicates or decomposable entries.
#! An omitted indecomposable would have a nonzero map from a listed
#! projective. Repeated almost split factorization would force this
#! map to factor through arbitrarily high radical powers, a contradiction.
#! @Arguments C, objects
#! @Returns a list of lists of morphisms or fail
DeclareOperation( "CompletenessCertificateFromProjectivesOrFail", [ IsList ] );

#! @Description
#! Check the injective and predecessors isomorphisms, the
#! indecomposable representatives and the radical powers. This does
#! not call discovery or the completeness certificate constructor.
#! @Arguments C, objects, witness
#! @Returns a boolean
DeclareOperation( "IsValidCompletenessCertificateFromInjectives", [ IsList, IsList ] );

#! @Description
#! Check the projective and successors isomorphisms, the
#! indecomposable representatives and the radical powers. This does
#! not call discovery or the completeness certificate constructor.
#! @Arguments C, objects, witness
#! @Returns a boolean
DeclareOperation( "IsValidCompletenessCertificateFromProjectives", [ IsList, IsList ] );

#! @Section Equalities for Objects
##
###################################

#! @Description
#! The arguments are two objects $a$ and $b$.
#! The output is <C>true</C> if $a = b$,
#! otherwise the output is <C>false</C>.
#! @Returns a boolean
#! @Arguments a,b
DeclareOperation( "IsEqualForObjects",
                  [ IsCapCategoryObject, IsCapCategoryObject ] );

#! @Description
#! The arguments are two objects $a$ and $b$.
#! The output is <C>true</C> if $a$ and $b$ are isomorphic,
#! that is, if there exists an isomorphism $a \to b$,
#! otherwise the output is <C>false</C>.
#! @Returns a boolean
#! @Arguments a,b
DeclareOperation( "IsIsomorphicForObjects",
                  [ IsCapCategoryObject, IsCapCategoryObject ] );

#! @Description
#! The arguments are two isomorphic objects $a$ and $b$.
#! The output is an isomorphism $a \to b$.
#! @Returns an isomorphism in $\mathrm{Hom}(a,b)$
#! @Arguments a,b
DeclareOperation( "SomeIsomorphismBetweenObjects",
                  [ IsCapCategoryObject, IsCapCategoryObject ] );

###################################
##
#! @Section Categorical Properties of Objects
##
###################################

#! @Description
#! The argument is an object $a$.
#! The output is <C>true</C> if $a$ is a bijective object,
#! otherwise the output is <C>false</C>.
#! @Returns a boolean
#! @Arguments a
DeclareProperty( "IsBijectiveObject",
                 IsCapCategoryObject );

#! @Description
#! The argument is an object $a$.
#! The output is <C>true</C> if $a$ is a projective object,
#! otherwise the output is <C>false</C>.
#! @Returns a boolean
#! @Arguments a
DeclareProperty( "IsProjective",
                 IsCapCategoryObject );

#! @Description
#! The argument is an object $a$.
#! The output is <C>true</C> if $a$ is an injective object,
#! otherwise the output is <C>false</C>.
#! @Returns a boolean
#! @Arguments a
DeclareProperty( "IsInjective",
                 IsCapCategoryObject );

#! @Description
#! The argument is an object $a$ of a category $\mathbf{C}$.
#! The output is <C>true</C> if $a$ is weak terminal $\mathbf{C}$,
#! otherwise the output is <C>false</C>.
#! @Returns a boolean
#! @Arguments a
DeclareProperty( "IsWeakTerminal",
                 IsCapCategoryObject );

#! @Description
#! The argument is an object $a$ of a category $\mathbf{C}$.
#! The output is <C>true</C> if $a$ is weak initial in $\mathbf{C}$,
#! otherwise the output is <C>false</C>.
#! @Returns a boolean
#! @Arguments a
DeclareProperty( "IsWeakInitial",
                 IsCapCategoryObject );

#! @Description
#! The argument is an object $a$ of a category $\mathbf{C}$.
#! The output is <C>true</C> if $a$ is isomorphic to the terminal object of $\mathbf{C}$, 
#! otherwise the output is <C>false</C>.
#! @Returns a boolean
#! @Arguments a
DeclareProperty( "IsTerminal",
                 IsCapCategoryObject );

#! @Description
#! The argument is an object $a$ of a category $\mathbf{C}$.
#! The output is <C>true</C> if $a$ is isomorphic to the initial object of $\mathbf{C}$, 
#! otherwise the output is <C>false</C>.
#! @Returns a boolean
#! @Arguments a
DeclareProperty( "IsInitial",
                 IsCapCategoryObject );

#! @Description
#! Return the two lists $[[i_1,\ldots,i_n],[p_1,\ldots,p_n]]$ of
#! embeddings $i_j:a_j \to a$ and projections $p_j:a \to a_j$ of a
#! Krull-Schmidt decomposition of <A>a</A>. The summands have local
#! endomorphism rings, $p_j i_j=1_{a_j}$, $p_j i_k=0$ for $j \ne k$,
#! and $\sum_j i_j p_j=1_a$. Keep repeated summands. For a zero object
#! return <C>[ [ ], [ ] ]</C>.
#! @Returns a list of two lists of morphisms
#! @Arguments a
DeclareAttribute( "KrullSchmidtDecompositionOfObject",
                  IsCapCategoryObject );

#! @Description
#! Try to construct the embeddings and projections of a Krull-Schmidt
#! decomposition of <A>a</A>. A successful result has the format of
#! <C>KrullSchmidtDecompositionOfObject</C>, including <C>[ [ ], [ ] ]</C>
#! for zero. The partial splitting derivation requires a complete family
#! of primitive projectors. If finding the family or any splitting returns <K>fail</K>, the
#! entire operation returns <K>fail</K> without deciding nonexistence.
#! @Returns a list of two lists of morphisms or <K>fail</K>
#! @Arguments a
DeclareAttribute( "KrullSchmidtDecompositionOfObjectOrFail",
                  IsCapCategoryObject );

#! @Description
#! Return the embeddings of the chosen indecomposable summands of <A>a</A>.
#! @Returns a list of morphisms
#! @Arguments a
DeclareAttribute( "EmbeddingsOfIndecomposableSummands",
                  IsCapCategoryObject );

#! @Description
#! Return the projections onto the chosen indecomposable summands of <A>a</A>.
#! @Returns a list of morphisms
#! @Arguments a
DeclareAttribute( "ProjectionsOntoIndecomposableSummands",
                  IsCapCategoryObject );

#! @Description
#! Return the chosen indecomposable summands of <A>a</A> in order, with multiplicities.
#! @Returns a list of objects
#! @Arguments a
DeclareAttribute( "IndecomposableSummandsOfObject",
                  IsCapCategoryObject );

#! @Description
#! Decide whether <A>a</A> is indecomposable. The zero object is excluded.
#! @Returns a boolean
#! @Arguments a
DeclareProperty( "IsIndecomposableObject",
                  IsCapCategoryObject );

#! @Description
#! Decide whether the endomorphism ring of <A>a</A> is local.
#! The zero ring is not considered local.
#! @Returns a boolean
#! @Arguments a
DeclareProperty( "IsLocalEndomorphismRing",
                 IsCapCategoryObject );

#! @Description
#! Return a list of nonzero, pairwise orthogonal primitive endomorphisms
#! of <A>a</A> whose sum is the identity. Return the empty list for a
#! zero object. No choice of splitting objects is required.
#! @Returns a list of morphisms
#! @Arguments a
DeclareAttribute( "PrimitiveIdempotentsOfIdentity",
                  IsCapCategoryObject );

#! @Description
#! Try to decide locality of the endomorphism ring for <A>a</A>.
#! Return the result of <C>IsLocalEndomorphismRing</C> when certified.
#! An inconclusive computation returns <K>fail</K>.
#! @Returns a boolean or <K>fail</K>
#! @Arguments a
DeclareAttribute( "IsLocalEndomorphismRingOrFail", IsCapCategoryObject );

#! @Description
#! Try to decide indecomposability for <A>a</A>.
#! Return the result of <C>IsIndecomposableObject</C> when certified.
#! An inconclusive computation returns <K>fail</K>.
#! @Returns a boolean or <K>fail</K>
#! @Arguments a
DeclareAttribute( "IsIndecomposableObjectOrFail", IsCapCategoryObject );

#! @Description
#! Try to compute a complete family of primitive projectors for <A>a</A>.
#! Return the result of <C>PrimitiveIdempotentsOfIdentity</C> when certified.
#! An inconclusive computation returns <K>fail</K>.
#! @Returns a list of morphisms or <K>fail</K>
#! @Arguments a
DeclareAttribute( "PrimitiveIdempotentsOfIdentityOrFail", IsCapCategoryObject );

#! @Description
#! Try to find an idempotent of <A>a</A> distinct from zero and the identity.
#! Return <K>fail</K> if none is found. Failure alone does not certify locality.
#! @Returns an endomorphism or fail
#! @Arguments a
DeclareAttribute( "NontrivialIdempotentOfObjectOrFail",
                  IsCapCategoryObject );

#! @Description
#! Test whether <A>es</A> consists of nonzero pairwise orthogonal
#! idempotents of <A>a</A> summing to its identity.
#! The empty family is complete precisely on a zero object.
#! @Returns a boolean
#! @Arguments a, es
DeclareOperation( "IsCompleteFamilyOfOrthogonalIdempotents",
                  [ IsCapCategoryObject, IsList ] );

#! @Description
#! Test whether <A>es</A> consists of nonzero pairwise orthogonal
#! primitive idempotents of <A>a</A> summing to its identity.
#! The empty family is complete precisely on a zero object.
#! @Returns a boolean
#! @Arguments a, es
DeclareOperation( "IsCompleteFamilyOfPrimitiveOrthogonalIdempotents",
                  [ IsCapCategoryObject, IsList ] );

#! @Description
#! Test whether <A>es</A> is a complete orthogonal family of primitive
#! idempotents of <A>a</A>. A failed condition gives <K>false</K>,
#! even when another corner is undecided. Return <K>fail</K> only
#! when no condition is false and some corner is undecided.
#! @Returns a boolean or <K>fail</K>
#! @Arguments a, es
DeclareOperation( "IsCompleteFamilyOfPrimitiveOrthogonalIdempotentsOrFail",
                  [ IsCapCategoryObject, IsList ] );

#! @Description
#! The argument is an object $a$ of a category $\mathbf{C}$.
#! The output is <C>true</C> if $a$ is isomorphic to the zero object of $\mathbf{C}$, 
#! otherwise the output is <C>false</C>.
#! @Returns a boolean
#! @Arguments a
DeclareProperty( "IsZeroForObjects",
                 IsCapCategoryObject );

#! @Description
#! The argument is an object $a$ of a category $\mathbf{C}$.
#! The output is <C>true</C> if $a$ is isomorphic to the zero object of $\mathbf{C}$, 
#! otherwise the output is <C>false</C>.
#! @Returns a boolean
#! @Arguments a
DeclareProperty( "IsZero",
                 IsCapCategoryObject );

###################################
##
#! @Section Random Objects
##
###################################

#! CAP provides two principal methods to generate random objects:
#!  * <E>By integers</E>: The integer is simply a parameter that can be used to create a random object.
#!  * <E>By lists</E>: The list is used when creating a random object would need more than one parameter. Lists offer more
#!    flexibility at the expense of the genericity of the methods. This happens because lists that are valid as input in
#!    some category may be not valid for other categories. Hence, these operations are not thought to be used in
#!    generic categorical algorithms.


#! @Description
#! The arguments are a category $C$ and an integer $n$.
#! The output is a random object in $C$.
#! @Returns an object in $C$
#! @Arguments C, n
DeclareOperation( "RandomObjectByInteger",
                  [ IsCapCategory, IsInt ] );

#! @Description
#! The arguments are a category $C$ and a list $L$.
#! The output is a random object in $C$.
#! @Returns an object in $C$
#! @Arguments C, L
DeclareOperation( "RandomObjectByList",
                  [ IsCapCategory, IsList ] );

#! @Description
#! These are convenient methods and they, depending on the input, delegate to one of the above methods.
#! @Arguments C, n
DeclareOperation( "RandomObject", [ IsCapCategory, IsInt ] );
#! @Arguments C, L
DeclareOperation( "RandomObject", [ IsCapCategory, IsList ] );
#! @EndGroup

###################################
##
#! @Section Tool functions for caches
##
###################################

#! @Description
#!  By default, CAP uses caches to store the values of Categorical operations.
#!  To get a value out of the cache, one needs to compare the input of a basic operation
#!  with its previous input. To compare objects in the category, IsEqualForCacheForObjects is
#!  used. By default, IsEqualForCacheForObjects falls back to IsEqualForCache (see ToolsForHomalg),
#!  which in turn defaults to recursive comparison for lists and `IsIdenticalObj` in all other cases.
#!  If you add a function via `AddIsEqualForCacheForObjects`, that function is used instead.
#!  A function $F: a,b \mapsto bool$ is expected there. The output has to be
#!  true or false. Fail is not allowed in this context.
#! @Arguments phi, psi
#! @Returns true or false
DeclareOperation( "IsEqualForCacheForObjects",
                  [ IsCapCategoryObject, IsCapCategoryObject ] );

###################################
##
#! @Section Object constructors
##
###################################

#! @Description
#! The arguments are a category $C$ and an object datum $a$
#! (type and semantics of the object datum depend on the category).
#! The output is an object of $C$ defined by $a$.
#! Note that by default this CAP operation is not cached. You can change this behaviour
#! by calling `SetCachingToWeak( C, "ObjectConstructor" )` resp. `SetCachingToCrisp( C, "ObjectConstructor" )`.
#! @Returns an object
#! @Arguments C, a
DeclareOperation( "ObjectConstructor",
                  [ IsCapCategory, IsObject ] );

#! @Description
#!   Shorthand for `ObjectConstructor( C, a )`.
#! @Returns an object
#! @Arguments a, C
DeclareOperation( "/",
                  [ IsObject, IsCapCategory ] );

#! @Description
#! The argument is a CAP category object <A>obj</A>.
#! The output is a datum which can be used to construct <A>obj</A>, that is,
#! `IsEqualForObjects( `<A>obj</A>`, ObjectConstructor( CapCategory( `<A>obj</A>` ), ObjectDatum( `<A>obj</A>` ) ) )`.
#! Note that by default this CAP operation is not cached. You can change this behaviour
#! by calling `SetCachingToWeak( C, "ObjectDatum" )` resp. `SetCachingToCrisp( C, "ObjectDatum" )`.
#! @Returns depends on the category
#! @Arguments obj
DeclareAttribute( "ObjectDatum",
                  IsCapCategoryObject );

###################################
##
#! @Section Well-Definedness of Objects
##
###################################

#! @Description
#! The argument is an object $a$.
#! The output is <C>true</C> if $a$ is well-defined,
#! otherwise the output is <C>false</C>.
#! @Returns a boolean
#! @Arguments a
DeclareOperation( "IsWellDefinedForObjects",
                  [ IsCapCategoryObject ] );

###################################
##
#! @Section SetOfObjects
##
###################################

#! @Description
#!  Return a duplicate free list of objects of the category <A>C</A>.
#!  The ordering of the returned list must always be the same.
#! @Arguments C
#! @Returns a list of &CAP; category objects
DeclareAttribute( "SetOfObjectsOfCategory",
        IsCapCategory );

#! @Description
#!  Return a duplicate free list of objects of the category <A>C</A>.
#!  The ordering of the returned list must always be the same.
#!  The corresponding &CAP; operation is <C>SetOfObjectsOfCategory</C>.
#! @Arguments C
#! @Returns a list of &CAP; category objects
DeclareAttribute( "SetOfObjects", IsCapCategory );

CapJitAddTypeSignature( "SetOfObjects", [ IsCapCategory ],
  function ( input_types )
    
    return CapJitDataTypeOfListOf( CapJitDataTypeOfObjectOfCategory( input_types[1].category ) );
    
end );

DeclareAttribute( "SetOfObjectsAsUnresolvableAttribute", IsCapCategory );

CapJitAddTypeSignature( "SetOfObjectsAsUnresolvableAttribute", [ IsCapCategory ],
  function ( input_types )
    
    return CapJitDataTypeOfListOf( CapJitDataTypeOfObjectOfCategory( input_types[1].category ) );
    
end );

###################################
##
#! @Section Projectives
##
###################################

#! For a given object $A$ in an abelian category having enough projectives,
#! the following commands allow us to compute some projective object $P$
#! together with an epimorphism $\pi: P \rightarrow A$.

## Main Operations and Attributes
#! @Description
#! The argument is an object $A$.
#! The output is some projective object $P$
#! for which there exists an epimorphism $\pi: P \rightarrow A$.
#! @Returns an object
#! @Arguments A
DeclareAttribute( "SomeProjectiveObject",
                  IsCapCategoryObject );

#! @Description
#! The argument is an object $A$.
#! The output is an epimorphism $\pi: P \rightarrow A$
#! with $P$ a projective object that equals the output of $\mathrm{SomeProjectiveObject}(A)$.
#! @Returns a morphism in $\mathrm{Hom}(P,A)$
#! @Arguments A
DeclareAttribute( "EpimorphismFromSomeProjectiveObject",
                  IsCapCategoryObject );

#! @Description
#! The arguments are an object $A$
#! and a projective object $P$ that equals the output of $\mathrm{SomeProjectiveObject}(A)$.
#! The output is an epimorphism $\pi: P \rightarrow A$.
#! @Returns a morphism in $\mathrm{Hom}(P,A)$
#! @Arguments A, P
DeclareOperation( "EpimorphismFromSomeProjectiveObjectWithGivenSomeProjectiveObject",
                  [ IsCapCategoryObject, IsCapCategoryObject ] );

#! @Description
#! The arguments are a morphism $\pi: P \rightarrow A$ with $P$ a projective, 
#! and an epimorphism $\epsilon: B \rightarrow A$.
#! The output is a morphism $\lambda: P \rightarrow B$ such that
#! $\epsilon \circ \lambda = \pi$.
#! @Returns a morphism in $\mathrm{Hom}(P,B)$
#! @Arguments pi, epsilon
DeclareOperation( "ProjectiveLift",
                  [ IsCapCategoryMorphism, IsCapCategoryMorphism ] );

###################################
##
#! @Section Injectives
##
###################################

#! For a given object $A$ in an abelian category having enough injectives,
#! the following commands allow us to compute some injective object $I$
#! together with a monomorphism $\iota: A \rightarrow I$.

## Main Operations and Attributes
#! @Description
#! The argument is an object $A$.
#! The output is some injective object $I$
#! for which there exists a monomorphism $\iota: A \rightarrow I$.
#! @Returns an object
#! @Arguments A
DeclareAttribute( "SomeInjectiveObject",
                  IsCapCategoryObject );

#! @Description
#! The argument is an object $A$.
#! The output is a monomorphism $\iota: A \rightarrow I$
#! with $I$ an injective object that equals the output of $\mathrm{SomeInjectiveObject}(A)$.
#! @Returns a morphism in $\mathrm{Hom}(I,A)$
#! @Arguments A
DeclareAttribute( "MonomorphismIntoSomeInjectiveObject",
                  IsCapCategoryObject );

#! @Description
#! The arguments are an object $A$
#! and an injective object $I$ that equals the output of $\mathrm{SomeInjectiveObject}(A)$.
#! The output is a monomorphism $\iota: A \rightarrow I$.
#! @Returns a morphism in $\mathrm{Hom}(I,A)$
#! @Arguments A, I
DeclareOperation( "MonomorphismIntoSomeInjectiveObjectWithGivenSomeInjectiveObject",
                  [ IsCapCategoryObject, IsCapCategoryObject ] );

##
#! @Description
#! The arguments are a monomorphism $\iota: B \rightarrow A$
#! and a morphism $\beta: B \rightarrow I$ where $I$ is an injective object.
#! The output is a morphism $\lambda: A \rightarrow I$ such that
#! $\lambda \circ \iota = \beta$.
#! @Returns a morphism in $\mathrm{Hom}(A,I)$
#! @Arguments iota, beta
DeclareOperation( "InjectiveColift",
                  [ IsCapCategoryMorphism, IsCapCategoryMorphism ] );

###################################
##
#! @Section Simplified Objects
##
###################################

#! Let $i$ be a positive integer or $\infty$.
#! For a given object $A$, an $i$-th simplified object of $A$ consists of
#! * an object $A_i$, 
#! * an isomorphism $\iota_A^i: A \rightarrow A_i$.
#! The idea is that the greater the $i$, the "simpler" the $A_i$ (but this could mean the harder the computation)
#! with $\infty$ as a possible value.

#! @Description
#! The argument is an object $A$.
#! The output is a simplified object $A_{\infty}$.
#! @Returns an object
#! @Arguments A
DeclareAttribute( "Simplify",
                  IsCapCategoryObject );

#! @Description
#! The arguments are an object $A$ and a positive integer $i$ or <C>infinity</C>.
#! The output is a simplified object $A_i$.
#! @Returns an object
#! @Arguments A, i
DeclareOperation( "SimplifyObject",
                  [ IsCapCategoryObject, IsObject ] );

#! @Description
#! The arguments are an object $A$ and a positive integer $i$ or <C>infinity</C>.
#! The output is an isomorphism to a simplified object $\iota_A^i: A \rightarrow A_i$.
#! @Returns a morphism in $\mathrm{Hom}(A,A_i)$
#! @Arguments A, i
DeclareOperation( "SimplifyObject_IsoFromInputObject",
                  [ IsCapCategoryObject, IsObject ] );

#! @Description
#! The arguments are an object $A$ and a positive integer $i$ or <C>infinity</C>.
#! The output is an isomorphism from a simplified object $(\iota_A^i)^{-1}: A_i \rightarrow A$
#! which is the inverse of the output of <C>SimplifyObject_IsoFromInputObject</C>.
#! @Returns a morphism in $\mathrm{Hom}(A_i,A)$
#! @Arguments A, i
DeclareOperation( "SimplifyObject_IsoToInputObject",
                  [ IsCapCategoryObject, IsObject ] );

###################################
##
#! @Section Dimensions
##
###################################

#! @Description
#! The argument is an object $A$.
#! The output is a the projective dimension of $A$.
#! @Returns a nonnegative integer or infinity
#! @Arguments A
DeclareAttribute( "ProjectiveDimension",
                  IsCapCategoryObject );

#! @Description
#! The argument is an object $A$.
#! The output is a the injective dimension of $A$.
#! @Returns a nonnegative integer or infinity
#! @Arguments A
DeclareAttribute( "InjectiveDimension",
                  IsCapCategoryObject );

#! @Description
#! Return the incoming components at an indecomposable a, one per generator over the source residue division algebras.
#! @Arguments a
#! @Returns a list of morphisms
DeclareAttribute( "ComponentsOfMinimalRightAlmostSplitMorphism", IsCapCategoryObject );

#! @Description
#! Return the outgoing components at an indecomposable a, one per generator over the target residue division algebras.
#! @Arguments a
#! @Returns a list of morphisms
DeclareAttribute( "ComponentsOfMinimalLeftAlmostSplitMorphism", IsCapCategoryObject );

#! @Description
#! Return the pair $[\Omega M\to P,P\to M]$ giving a short exact sequence with projective middle object. Minimality is not required.
#! @Arguments M
#! @Returns a list of morphisms
DeclareAttribute( "ProjectiveResolutionStep", IsCapCategoryObject );

#! @Description
#! Return the pair $[M\to I,I\to\Omega^{-1}M]$ giving a short exact sequence with injective middle object.
#! @Arguments M
#! @Returns a list of morphisms
DeclareAttribute( "InjectiveResolutionStep", IsCapCategoryObject );

#! @Description
#! Return the first map of the chosen projective resolution step.
#! @Arguments M
#! @Returns a morphism
DeclareAttribute( "SyzygyEmbedding", IsCapCategoryObject );

#! @Description
#! Return the second map of the chosen injective resolution step.
#! @Arguments M
#! @Returns a morphism
DeclareAttribute( "CosyzygyProjection", IsCapCategoryObject );

#! @Description
#! Return the kernel of the chosen projective epimorphism.
#! @Arguments M
#! @Returns an object
DeclareAttribute( "SyzygyObject", IsCapCategoryObject );

#! @Description
#! Return the cokernel of the chosen injective monomorphism.
#! @Arguments M
#! @Returns an object
DeclareAttribute( "CosyzygyObject", IsCapCategoryObject );

#! @Description
#! Return representatives of a basis of $\operatorname{Ext}^n(M,N)$ as maps $\Omega^n M\to N$ modulo maps extending to the preceding projective. Degree zero gives the external Hom basis.
#! @Arguments M, N, n
#! @Returns a list of morphisms
DeclareOperation( "BasisOfExtByProjectives", [ IsCapCategoryObject, IsCapCategoryObject, IsInt ] );

#! @Description
#! Return representatives of a basis of $\operatorname{Ext}^n(M,N)$ as maps $M\to\Omega^{-n}N$ modulo maps lifting to the preceding injective. Degree zero gives the external Hom basis.
#! @Arguments M, N, n
#! @Returns a list of morphisms
DeclareOperation( "BasisOfExtByInjectives", [ IsCapCategoryObject, IsCapCategoryObject, IsInt ] );

#! @Description
#! Return the dimension of $\operatorname{Ext}^n(M,N)$ by dimension shifting in either argument.
#! @Arguments M, N, n
#! @Returns a nonnegative integer
DeclareOperation( "DimensionOfExt", [ IsCapCategoryObject, IsCapCategoryObject, IsInt ] );

#! @Description
#! Return a basis of $\operatorname{Ext}^n(M,N)$ represented by exact sequences from $N$ to $M$, omitting the outer zero maps. Each list has $n+1$ entries. In degree zero each list contains one map from $M$ to $N$.
#! @Arguments M, N, n
#! @Returns a list of lists of morphisms
DeclareOperation( "BasisOfExt", [ IsCapCategoryObject, IsCapCategoryObject, IsInt ] );

#! @Description
#! Return pairs of maps representing a basis of short exact extensions of <A>M</A> by <A>N</A>.
#! @Arguments M, N
#! @Returns a list of lists of morphisms
DeclareOperation( "BasisOfExtOne", [ IsCapCategoryObject, IsCapCategoryObject ] );

#! @Description
#! Compare a Yoneda sequence with the chosen resolution and return a representative $\Omega^n X\to Y$.
#! @Arguments X, Y, n, sequence
#! @Returns a morphism
DeclareOperation( "ProjectiveRepresentativeOfExtension", [ IsCapCategoryObject, IsCapCategoryObject, IsInt, IsList ] );

#! @Description
#! Return a representative $\Omega^n X\to Y$ of a vector in the ordered <C>BasisOfExt</C>.
#! @Arguments X, Y, n, coefficients
#! @Returns a morphism
DeclareOperation( "ProjectiveRepresentativeFromExtCoefficients", [ IsCapCategoryObject, IsCapCategoryObject, IsInt, IsList ] );

#! @Description
#! Express a representative $\Omega^n X\to Y$ in <C>BasisOfExt</C> modulo coboundaries.
#! @Arguments X, Y, n, f
#! @Returns a list of scalars
DeclareOperation( "ExtCoefficientsOfProjectiveRepresentative", [ IsCapCategoryObject, IsCapCategoryObject, IsInt, IsCapCategoryMorphism ] );

#! @Description
#! Compare a Yoneda sequence with the chosen resolution and return a representative $X\to\Omega^{-n} Y$.
#! @Arguments X, Y, n, sequence
#! @Returns a morphism
DeclareOperation( "InjectiveRepresentativeOfExtension", [ IsCapCategoryObject, IsCapCategoryObject, IsInt, IsList ] );

#! @Description
#! Return a representative $X\to\Omega^{-n} Y$ of a vector in the ordered <C>BasisOfExt</C>.
#! @Arguments X, Y, n, coefficients
#! @Returns a morphism
DeclareOperation( "InjectiveRepresentativeFromExtCoefficients", [ IsCapCategoryObject, IsCapCategoryObject, IsInt, IsList ] );

#! @Description
#! Express a representative $X\to\Omega^{-n} Y$ in <C>BasisOfExt</C> modulo coboundaries.
#! @Arguments X, Y, n, f
#! @Returns a list of scalars
DeclareOperation( "ExtCoefficientsOfInjectiveRepresentative", [ IsCapCategoryObject, IsCapCategoryObject, IsInt, IsCapCategoryMorphism ] );

#! @Description
#! Express an exact sequence from $Y$ to $X$ in <C>BasisOfExt</C>. In degree zero supply a singleton list containing a map from $X$ to $Y$.
#! @Arguments X, Y, n, sequence
#! @Returns a list of scalars
DeclareOperation( "CoefficientsOfExtension", [ IsCapCategoryObject, IsCapCategoryObject, IsInt, IsList ] );

#! @Description
#! Construct a sequence in the convention of <C>BasisOfExt</C> from its coordinates. This inverts <C>CoefficientsOfExtension</C> up to Yoneda equivalence.
#! @Arguments X, Y, n, coefficients
#! @Returns a list of morphisms
DeclareOperation( "ExtensionFromCoefficients", [ IsCapCategoryObject, IsCapCategoryObject, IsInt, IsList ] );

#! @Description
#! For <A>objects</A> equal to $[X,Y,Z]$, compose <A>alpha</A> in $\operatorname{Ext}^m(X,Y)$ with <A>beta</A> in $\operatorname{Ext}^n(Y,Z)$ in this order. All three coordinate vectors use <C>BasisOfExt</C>. Degree zero uses ordinary composition.
#! @Arguments objects, m, n, alpha, beta
#! @Returns a list of scalars
DeclareOperation( "YonedaProduct", [ IsList, IsInt, IsInt, IsList, IsList ] );

#! @Description
#! Compose projective representatives <A>f</A> and <A>g</A> in this order.
#! Supply the successive projective resolution steps at the source and range
#! of <A>f</A>, one pair of maps per degree of <A>g</A>, starting at degree one.
#! Each step follows the convention of <C>ProjectiveResolutionStep</C>.
#! Return the lift and induced boundary map at each step in order,
#! followed by the product representative. Empty lists give ordinary composition.
#! @Arguments f, g, source_steps, target_steps
#! @Returns a list of morphisms
DeclareOperation( "YonedaProductWithGivenProjectiveResolutionSteps", [ IsCapCategoryMorphism, IsCapCategoryMorphism, IsList, IsList ] );

#! @Description
#! Compose injective representatives <A>f</A> and <A>g</A> in this order.
#! Supply the successive injective resolution steps at the source and range
#! of <A>g</A>, one pair of maps per degree of <A>f</A>, starting at degree one.
#! Each step follows the convention of <C>InjectiveResolutionStep</C>.
#! Return the colift and induced boundary map at each step in order,
#! followed by the product representative. Empty lists give ordinary composition.
#! @Arguments f, g, source_steps, target_steps
#! @Returns a list of morphisms
DeclareOperation( "YonedaProductWithGivenInjectiveResolutionSteps", [ IsCapCategoryMorphism, IsCapCategoryMorphism, IsList, IsList ] );
