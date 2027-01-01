import OrdinalAnalysisAdaptersTransfer436.MachineScopes
import OrdinalAnalysis.ScopedRefutation

/-! The same bounded-register compiler is well typed on its proved unary
measure fragment and cannot be universally typed on the entire actual
RCA₀ or WKL₀ accepted-source family. The negative dictionary fixes the
larger target instead of merely failing to reuse the smaller dictionary. -/
set_option autoImplicit false
namespace Ground.MachineScopes.Refutations
open OrdinalAnalysis OrdinalAnalysis.Scoped OrdinalAnalysis.Adapters
open OrdinalAnalysis.Capability.Reduction
open Scheduled.Runtime (machine)

def widerScope (wkl : Bool) : Site :=
  { scope wkl with
    presentation := (wider wkl, machine wkl)
    admitted := Source.accepted wkl }

scoped instance universalTypingRefuted (wkl : Bool) :
    RefutedAt (widerScope wkl) (key wkl) (onSite CompiledTyping) :=
  installRefutation _ _ _ (noUniversalTyping wkl)

open scoped Ground.MachineScopes.Refutations in
theorem noUniversalCompilerTyping (wkl : Bool) :
    onSite CompiledTyping (widerScope wkl) → False :=
  readRefutation (widerScope wkl) (key wkl) (onSite CompiledTyping)

open scoped Ground.MachineScopes.Refutations in
/-- The positive and negative claims concern exactly the same executable
compiler and distinct mathematical domains. -/
theorem exactSeparation (wkl : Bool) :
    onSite CompiledTyping (scope wkl) ∧ ¬ onSite CompiledTyping (widerScope wkl) :=
  ⟨compiledTyping wkl, noUniversalCompilerTyping wkl⟩

#print axioms universalTypingRefuted
#print axioms exactSeparation
end Ground.MachineScopes.Refutations
