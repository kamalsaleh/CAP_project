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

#! @Description
#! Normalize an installed operation for type analysis. Direct category captures
#! become extra formal arguments in first-use order. The returned paths are
#! depths in the UnderlyingCategory chain, starting at zero. Unknown category
#! captures reject the analysis. Captured non-category values may remain.
#! @Arguments cat, operation_name
#! @Returns a record or fail
DeclareGlobalFunction( "CapJitAbstractCategoryOperation" );
DeclareGlobalFunction( "CAP_JIT_INTERNAL_ABSTRACT_TYPE" );

#! @Description
#! Read a single direct constructor from a GAP file and identify its base
#! argument, filters, datum callbacks and guarded operation registration.
#! @Arguments path, operation
#! @Returns a record or fail
DeclareGlobalFunction( "CapJitConstructorPlan" );

#! @Description
#! Infer the datum types and compile an operation over a fresh abstract
#! underlying category. The caller must enforce the returned requirements.
#! @Arguments plan, operation
#! @Returns a record or fail
DeclareGlobalFunction( "CapJitCompileConstructorOperation" );
