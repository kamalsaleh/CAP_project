gap> START_TEST( "InstallationPlans" );
gap> LoadPackage( "CompilerForCAP", false );;
gap> installer111 := function( cat )
>     local base;
>     base := cat;
>     if ForAll( [ "PreCompose", "IdentityMorphism" ], op -> CanCompute( base, op ) ) then
>         return true;
>     fi;
>     return false;
> end;;
gap> test111 := SYNTAX_TREE( installer111 ).stats.statements[2].branches[1].condition;;
gap> guard111 := CAP_JIT_INTERNAL_PLAN_EXPRESSION( test111, [ rec( kind := "self" ), rec( kind := "base" ) ] );;
gap> List( guard111.args, x -> x.operation );
[ "PreCompose", "IdentityMorphism" ]
gap> base111 := CreateCapCategory( "guard test" );;
gap> recv111 := CreateCapCategory( "receiver" );;
gap> CapJitEvaluateInstallationGuard( guard111, recv111, base111 );
false
gap> AddPreCompose( base111, function( category, f, g ) return f; end );;
gap> CapJitEvaluateInstallationGuard( guard111, recv111, base111 );
false
gap> AddIdentityMorphism( base111, function( category, object ) return fail; end );;
gap> CapJitEvaluateInstallationGuard( guard111, recv111, base111 );
true
gap> CapJitEvaluateInstallationGuard( guard111, base111, recv111 );
false
gap> unknown111 := rec( kind := "unknown" );;
gap> CapJitEvaluateInstallationGuard( rec( kind := "not", arg := unknown111 ), recv111, base111 );
fail
gap> CapJitEvaluateInstallationGuard( rec( kind := "all", args := [ false, unknown111 ] ), recv111, base111 );
false
gap> CapJitEvaluateInstallationGuard( rec( kind := "choose", args := [ true, false, unknown111 ] ), recv111, base111 );
false
gap> graph111 := CapJitDerivationPlan();;
gap> graph111.operations = SortedList( Operations( CAP_INTERNAL_DERIVATION_GRAPH ) );
true
gap> Length( graph111.ordinary ) = Sum( graph111.operations, n -> Length( DerivationsOfOperation( CAP_INTERNAL_DERIVATION_GRAPH, n ) ) );
true
gap> Length( graph111.final ) = Length( CAP_INTERNAL_FINAL_DERIVATION_LIST );
true
gap> math112 := CapJitMathematicalPlan();;
gap> Length( math112.ordinary ) = Length( graph111.ordinary ) and Length( math112.final ) = Length( graph111.final );
true
gap> ForAll( math112.implications, r -> IsSubset( math112.properties, Union( r.premises, r.conclusions ) ) );
true
gap> ForAny( math112.implications, r -> r.premises = [ "IsAbelianCategory" ] and "IsAdditiveCategory" in r.conclusions );
true
gap> ForAny( math112.implications, r -> Length( r.premises ) > 1 and "IsPreAbelianCategory" in r.conclusions );
true
gap> math112.testers[Position( math112.properties, "IsAbelianCategory" )];
"HasIsAbelianCategory"
gap> STOP_TEST( "InstallationPlans" );
