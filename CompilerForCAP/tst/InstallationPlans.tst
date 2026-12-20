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
gap> path113 := Filename( DirectoryTemporary(), "constructor.gi" );;
gap> PrintTo( path113, "FunctionWithNamedArguments( rec(), function(opts,base) local c; c:=CreateCapCategory(\"test\"); SetUnderlyingCategory(c,base); SetIsAdditiveCategory(c,true); if HasIsAbelianCategory(base) then SetIsAbelianCategory(c,IsAbelianCategory(base)); else SetIsFiniteCategory(c,false); fi; return c; end );" );;
gap> missing113 := not IsBoundGlobal( "SetUnderlyingCategory" );;
gap> if missing113 then BindGlobal( "SetUnderlyingCategory", ReturnFail ); fi;
gap> assignments113 := CapJitPropertyPlan( path113 );;
gap> if missing113 then MakeReadWriteGlobal( "SetUnderlyingCategory" ); UnbindGlobal( "SetUnderlyingCategory" ); fi;
gap> List( assignments113, a -> a.property ) = [ "IsAdditiveCategory", "IsAbelianCategory", "IsFiniteCategory" ];
true
gap> assignments113[1].value and IsEmpty( assignments113[1].guard.args );
true
gap> assignments113[2].value = rec( kind := "query", query := "IsAbelianCategory", target := rec( kind := "base" ) );
true
gap> assignments113[3].guard.args[1] = rec( kind := "not", arg := assignments113[2].guard.args[1] ) and not assignments113[3].value;
true
gap> path114 := Filename( DirectoryTemporary(), "factories.gi" );;
gap> PrintTo( path114, "BindGlobal(\"ExampleOne\", function(m) local c; c:=CreateCapCategory(\"x\":overhead:=false); SetIsAdditiveCategory(c,true); return c; end ); BindGlobal(\"ExampleTwo\", function(m) local c; c:=ReinterpretationOfCategory(m,rec()); return c; end );" );;
gap> plans114 := CapJitConstructorPlans( path114 );;
gap> List( plans114, p -> p.constructor ) = [ "ExampleOne", "ExampleTwo" ];
true
gap> List( plans114, p -> p.factory ) = [ "CreateCapCategory", "ReinterpretationOfCategory" ];
true
gap> plans114[1].assignments[1].property = "IsAdditiveCategory" and plans114[2].inherit = rec( kind := "argument", index := 1 );
true
gap> traits115 := CapJitConstructorTraits( [ "IsAbelianCategory", "IsAdditiveCategory", "MissingTestFilter115" ] );;
gap> traits115.unavailable = [ "MissingTestFilter115" ] and "IsAdditiveCategory" in traits115.entries.IsAbelianCategory.properties;
true
gap> path115 := Filename( DirectoryTemporary(), "overloads.gi" );;
gap> PrintTo( path115, "InstallMethod( IdentityMorphism, [ IsAdditiveCategory ], IdFunc ); InstallOtherMethod( IdentityMorphism, [ IsAbelianCategory ], IdFunc );" );;
gap> family115 := CapJitConstructorOverloads( path115, "IdentityMorphism", "IdFunc" );;
gap> List( family115.methods, m -> m.dominates ) = [ [], [ 1 ] ] and IsEmpty( family115.rejected );
true
gap> pre116 := CapJitArgumentRequirements( [ IsCapCategory and IsAdditiveCategory, HasIsAdditiveCategory, HasName ] );;
gap> Set( List( pre116[1], a -> a.kind ) ) = [ "mathematical", "structural" ];
true
gap> pre116[2] = [ rec( kind := "known", fact := "IsAdditiveCategory" ) ] and pre116[3] = [ rec( kind := "attribute", fact := "Name" ) ];
true
gap> guard116 := function( cat )
>   local operations, op;
>   operations := [ "IdentityMorphism", "PreCompose" ];
>   for op in operations do
>     if not CanCompute( cat, op ) then Error( "missing capability" ); fi;
>   od;
>   if not CanCompute( cat, "ZeroObject" ) then TryNextMethod(); fi;
> end;;
gap> checks116 := CapJitConstructorChecks( guard116, 0 );;
gap> List( checks116, a -> a.fact ) = [ "IdentityMorphism", "PreCompose", "ZeroObject" ] and List( checks116, a -> a.effect ) = [ "error", "error", "next" ];
true
gap> STOP_TEST( "InstallationPlans" );
