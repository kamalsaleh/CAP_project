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
