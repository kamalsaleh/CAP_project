# SPDX-License-Identifier: GPL-2.0-or-later
#! @Chapter Constructor type inference
#! @Section Optional local signatures

#! @Description
#! Inspect a typed object or morphism constructor and its registered helpers.
#! The second argument is "ObjectConstructor" or "MorphismConstructor".
#! Results are candidate records for the exact category instance. Unsupported
#! paths yield no candidates. With non-interactive GAP errors a failed inspection
#! returns fail. Check other construction paths before trusting a prediction.
#! @Arguments category, operation_name
#! @Returns a list of records or fail
DeclareGlobalFunction( "CapJitConstructorAttributes" );

#! @Description
#! Build a local fallback for the CapJitMissingType option. Only unique matches
#! apply. Existing signatures take precedence. Use a fresh category for each
#! compilation policy because compiled operation trees may be cached.
#! @Arguments rows
#! @Returns a function
DeclareGlobalFunction( "CapJitConstructorAttributeLookup" );
