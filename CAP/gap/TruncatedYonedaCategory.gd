# SPDX-License-Identifier: GPL-2.0-or-later
#! @Chapter Truncated Yoneda categories
#! @Section Construction and homogeneous components

DeclareCategory( "IsTruncatedYonedaCategory", IsCapCategory );
DeclareCategory( "IsObjectInTruncatedYonedaCategory", IsCapCategoryObject );
DeclareCategory( "IsMorphismInTruncatedYonedaCategory", IsCapCategoryMorphism );
DeclareAttribute( "UnderlyingCategory", IsTruncatedYonedaCategory );
DeclareAttribute( "UnderlyingObject", IsObjectInTruncatedYonedaCategory );

#! @Description
#! For a Hom-finite linear category <A>C</A> return the category with the
#! same objects and morphism spaces $\bigoplus_{i=0}^d \operatorname{Ext}^i(X,Y)$.
#! Products of total degree greater than <A>d</A> vanish. Positive bounds
#! require computable Yoneda products and extension coordinates.
#! Use <C>ObjectConstructor( E, X )</C> to regard an ambient object in E.
#! Morphism data are lists of coordinate vectors ordered by increasing degree.
#! For positive bounds use the ordered <C>BasisOfExt</C> in every degree.
#! At bound zero use the ambient Hom basis directly.
#! @Arguments C, d
#! @Returns a category
DeclareOperation( "TruncatedYonedaCategory", [ IsCapCategory, IsInt ] );

#! @Description
#! Return the highest retained degree.
#! @Arguments E
DeclareAttribute( "YonedaTruncationDegree", IsTruncatedYonedaCategory );

#! @Description
#! Return the dimensions of the homogeneous components in degrees zero through the bound.
#! @Arguments X, Y
DeclareOperation( "YonedaExtDimensions", [ IsObjectInTruncatedYonedaCategory, IsObjectInTruncatedYonedaCategory ] );

#! @Description
#! Return the coordinate vectors in increasing degree. Empty vectors represent zero-dimensional blocks.
#! @Arguments f
DeclareAttribute( "YonedaCoordinates", IsMorphismInTruncatedYonedaCategory );

#! @Description
#! Construct a homogeneous map from the given graded objects and degree <A>n</A> coordinates.
#! @Arguments X, Y, n, row
DeclareOperation( "HomogeneousYonedaMorphism", [ IsObjectInTruncatedYonedaCategory, IsObjectInTruncatedYonedaCategory, IsInt, IsList ] );

#! @Description
#! Return the degree <A>n</A> component as a morphism with the same endpoints.
#! @Arguments f, n
DeclareOperation( "YonedaComponent", [ IsMorphismInTruncatedYonedaCategory, IsInt ] );

#! @Description
#! Embed the underlying category by maps concentrated in degree zero.
#! @Arguments E
DeclareAttribute( "DegreeZeroYonedaEmbedding", IsTruncatedYonedaCategory );

#! @Description
#! Project onto degree zero. This functor is a retraction of
#! <C>DegreeZeroYonedaEmbedding</C>.
#! @Arguments E
DeclareAttribute( "DegreeZeroYonedaProjection", IsTruncatedYonedaCategory );
