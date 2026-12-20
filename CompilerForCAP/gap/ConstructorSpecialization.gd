# SPDX-License-Identifier: GPL-2.0-or-later

#! @Description
#! Project named filters onto a finite vocabulary and the registered
#! categorical properties. Unavailable names are reported separately.
#! @Arguments names
#! @Returns a record
DeclareGlobalFunction( "CapJitConstructorTraits" );

#! @Description
#! Inspect direct method installations for an operation in the supplied
#! source files. Export literal argument requirements, strictly less
#! specific alternatives and source-level forwarding steps to a constructor.
#! Only default option forwarding is considered. Reject incomplete method
#! families, unknown expressions, missing routes and nonunique maxima.
#! This analysis does not implement GAP method ranking or execute methods.
#! @Arguments paths, operation, constructor
#! @Returns a record or fail
DeclareGlobalFunction( "CapJitConstructorOverloads" );

#! @Description
#! Classify a literal argument signature as lists of atomic requirements.
#! A known property can be false. An available attribute need not be true.
#! @Arguments filters
#! @Returns a list
DeclareGlobalFunction( "CapJitArgumentRequirements" );

#! @Description
#! Snapshot the active first-match order for one operation and arity.
#! Each row carries the requirements of every argument. Reject rows with
#! unsupported family predicates. This records first dispatch only.
#! @Arguments operation, arity
#! @Returns a list
DeclareGlobalFunction( "CapJitMethodPrerequisites" );

#! @Description
#! Extract simple top-level failure checks from a function or its syntax
#! tree. The offset counts leading implicit arguments. Results are partial,
#! not a proof of all preconditions. Never invoke the function during export.
#! @Arguments fn, offset
#! @Returns a list
DeclareGlobalFunction( "CapJitConstructorChecks" );
