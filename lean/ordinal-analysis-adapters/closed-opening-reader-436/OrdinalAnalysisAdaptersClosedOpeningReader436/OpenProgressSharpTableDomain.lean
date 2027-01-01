import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSharpFinal
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressNativeDomain
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressNativeAtoms
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 200000
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open Aperture.Bridge Aperture.PRA UniformHenkin PRSource
open L2Logic.ACA0.DefinableSets
open Aperture.Graded Aperture.Graded.Port Aperture.Graded.Port.Numerical
open Aperture.Batch Aperture.KB Aperture.Tree
open Ordinal ParameterFreeReaders.Buchholz
open scoped Ordinal
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool}
variable (n d : Nat) (parity : GraphParity base)
variable (s : Seed (nativeBank n d n) (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressSharpTableDomain : Ops M := modelOps parity s
local instance instModelOpenProgressSharpTableDomain : Model M := modelPRA parity s

def nativeTableDefinable (i : Nat) :
    s.Definable ES HE (fun xs : Fin 1→M=>evalUnary parity s (table n d i) (xs 0)) := by
  refine ⟨table n d i,fun _=>s.zero ES HE,?_⟩
  intro xs
  have he : s.envPrefix ES HE xs (fun _=>s.zero ES HE)=Seed.bindEnv (xs 0) (fun _=>s.zero ES HE) := by
    funext j
    cases j with
    | zero=>rfl
    | succ j=>
      have e := s.envPrefixParam ES HE xs (fun _=>s.zero ES HE) j
      rw [Nat.add_comm 1 j] at e
      exact e
  rw [he]
  rfl

theorem actualTableDef (atoms : AtomDictionary parity s) (i : Nat) (hi : i≤n) :
    Def (modelArithmetic parity s) (thresholdPred parity s) (bundledRows parity s) 1
      (fun xs : Fin 1→M=>evalUnary parity s (table n d i) (xs 0)) :=
  sourceDefinableDSet parity s atoms
    (nativeTableDefinable n d parity s i) (by
      rw [nativeBankLength]
      exact (table n d i).lower_mono hi (tableLower n d i))

#print axioms actualTableDef
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
