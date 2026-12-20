# SPDX-License-Identifier: GPL-2.0-or-later
#! @Chapter Constructor type inference
#! @Section Symbolic category parameters
#! @Description
#! Create a fresh parameter for one unknown category. Reuse it only for inputs
#! known to belong to the same category. Its identifier is session local.
#! @Returns a record
DeclareGlobalFunction( "CapJitCategoryParameter" );

#! @Description
#! Build a generic CAP type over a parameter. Supported roles include category,
#! object, morphism, twocell and their homogeneous cell lists. A list asserts
#! a common category for every element. No category is constructed.
#! @Arguments role, parameter
#! @Returns a type record or fail
DeclareGlobalFunction( "CapJitTypeOverCategoryParameter" );

DeclareGlobalFunction( "CAP_JIT_INTERNAL_PARAMETER_OF_TYPE" );
DeclareGlobalFunction( "CAP_JIT_INTERNAL_SYMBOLIC_RESULT" );

#! @Description
#! Create an outer category parameter with specified symbolic datum types.
#! Each datum is a cell or homogeneous list type over an earlier parameter,
#! or fail for an unknown datum. No candidate is inferred from false alone.
#! @Arguments object_datum, morphism_datum
#! @Returns a record
DeclareGlobalFunction( "CapJitCategoryParameterWithDataTypes" );
