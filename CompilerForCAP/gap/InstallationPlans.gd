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

#! @Description
#! Positive Horn rules over registered categorical properties. Conditions follow
#! CapJitDerivationPlan order in the same loaded package environment. A property
#! query tests truth, its tester checks knowledge (including known false).
#! Other queries require external facts. Reject unknown nodes before execution.
#! The properties and testers lists correspond positionally. Start with true
#! properties and add conclusions whenever all premises are present, until
#! stable. Explicit false facts contribute only to tester knowledge. This
#! projection considers singleton properties and registered positive conjunctions.
#! It does not cover arbitrary conditional methods or negative implications.
#! @Returns a record
DeclareGlobalFunction( "CapJitMathematicalPlan" );

#! @Description
#! Extract ordered, guarded assignments to registered categorical properties
#! from a single named-argument constructor and its local installer functions.
#! Assumes valid constructor inputs. Only direct setters and one-argument
#! installer calls on the receiver are tracked. Reject unknown expressions.
#! @Arguments path
#! @Returns a list of records or fail
DeclareGlobalFunction( "CapJitPropertyPlan" );

#! @Description
#! Inventory top-level local factory assignments in function bodies. Accept
#! a source path or list of paths including installer definitions. Records
#! separate inherited positive properties (model or option) from explicit
#! assignments. Argument positions count named option records and varargs.
#! A model reference requires an independently supplied modeling category.
#! This is a partial source analysis, not a certificate of completeness.
#! @Arguments paths
#! @Returns a list of candidate plans or fail
DeclareGlobalFunction( "CapJitConstructorPlans" );
