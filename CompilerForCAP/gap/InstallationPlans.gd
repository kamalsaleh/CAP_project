# SPDX-License-Identifier: GPL-2.0-or-later
#! @Description
#! Inspect a direct named CAP constructor in a trusted source file.
#! Return conditional primitive registration sites in source order.
#! Conditions are data over the underlying category and the configured
#! receiver. The result is not a list of final computable operations.
#! Unsupported conditions are marked unknown and must not enable methods.
#! @Arguments path
#! @Returns a list of records or fail
DeclareGlobalFunction( "CapJitInstallationPlan" );

#! @Description
#! Evaluate a condition from CapJitInstallationPlan on a configured receiver
#! and its underlying category. Return fail for unsupported expressions.
#! @Arguments condition, receiver, base
#! @Returns true, false or fail
DeclareGlobalFunction( "CapJitEvaluateInstallationGuard" );

DeclareGlobalFunction( "CAP_JIT_INTERNAL_PLAN_SEQUENCE" );
DeclareGlobalFunction( "CAP_JIT_INTERNAL_PLAN_EXPRESSION" );

#! @Description
#! Snapshot the loaded CAP derivation graph and ordered final bundles
#! as data. Names of filters and callback markers are descriptive only.
#! Applying a rule still requires its category predicate to hold.
#! @Returns a record
DeclareGlobalFunction( "CapJitDerivationPlan" );
