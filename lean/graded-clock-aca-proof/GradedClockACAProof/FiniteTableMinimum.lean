import GradedClockACAProof.GeneralUpper
import ArithmeticHenkin.DefinableContextSound

/-! Arithmetic derivation of the exact padded-board minimum from the
finite supplied table equations, without quantifying over or constructing
any new analytic set. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.GeneralUpper
open L2Logic L2Logic.L2 L2Logic.ACA0.Context
open L2Logic.Arithmetized L2Logic.Arithmetized.Cone
open L2Logic.ACA0.ArithmeticHenkin
open Aperture.Bridge

def tableContext (n d : Nat) : List L2.Form :=
  (Layers.tower n d 1 n).map Pi11CA0.Tests.Layer.setup

/-- The set parameter 1 is retained freely; no illicit generalization
over an input that occurs in table hypotheses. -/
theorem minimumFromTables {Θ : L2.Form→Prop} (n d : Nat) (positive : 0<n) :
    D Θ (tableContext n d) (rootGood 1 entire (.check (orderPR n d))) := by
  apply padGood (ProgramLaws.padLaws n d)
  apply unionGood Lexical.comparator
  · exact lift (T:=Θ) (Γ:=tableContext n d) (arrowRoot d 1)
  · rw [ProgramLaws.other, ite_eq_right (by omega : n ≠ 0)]
    exact Root.fromStart (boardNextPR n d) 1 (startFromTables n d 1 positive)

#print axioms minimumFromTables
end Aperture.Graded.Port.Numerical.GeneralUpper

namespace L2Logic.ACA0.DefinableSets
open L2Logic.L2 L2Logic.ACA0.Context
universe u
variable {M : Type u} {A : Arithmetic M} {P Q : M→Prop}

open Aperture.Graded.Port.Numerical.GeneralUpper
open L2Logic.Arithmetized.Cone
open Aperture.Graded.Port.Numerical

/-- Arbitrary arithmetic model with its actual definable-set expansion;
no countability or Henkin name assumption is needed for this direct route. -/
theorem minimumInDefinableModel (H : PAWithPredicates A P Q)
    (a : NEnv M) (s : SEnv A P Q) (n d : Nat) (positive : 0<n)
    (tables : ∀ q∈tableContext n d,holds A q a s) :
    holds A (rootGood 1 entire (.check (orderPR n d))) a s :=
  contextSound H (fun _ h=>False.elim h) (minimumFromTables n d positive) a s tables

#print axioms minimumInDefinableModel
end L2Logic.ACA0.DefinableSets
