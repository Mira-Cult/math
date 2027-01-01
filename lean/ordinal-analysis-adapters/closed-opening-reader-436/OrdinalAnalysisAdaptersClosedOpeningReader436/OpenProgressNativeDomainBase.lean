import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressLayerEquiv
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressNativeCompileRead
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressLayerSetupRead
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressDSetGraphRead
import GradedClockACAProof.FiniteTableMinimum
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 120000
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open Aperture.Bridge Aperture.PRA UniformHenkin PRSource
open Aperture.Graded.Port.Numerical
open Aperture.Graded.Port.Numerical.GeneralUpper
open L2Logic.ACA0.DefinableSets
open L2Logic.Arithmetized L2Logic.Arithmetized.Cone
open L2Logic.Pi11CA0.Tests (Layer)
open L2Logic.ACA0.Context
open Aperture.Graded.ArrowFloor.Candidate (modelHolds)
open Aperture.PRA.Packed.Rows
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool}
variable (n d : Nat) (parity : GraphParity base)
variable (s : Seed (nativeBank n d n) (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressNativeDomainBase : Ops M := modelOps parity s
local instance instModelOpenProgressNativeDomainBase : Model M := modelPRA parity s
local notation "A" => modelArithmetic parity s
local notation "P" => thresholdPred parity s
local notation "Q" => bundledRows parity s
local notation "D" => s.Definable ES HE
local notation "SetD" => DSet A P Q

/-- Only the actual finite table predicates and the actual canonical
branch counterexamples require the reverse arithmetic-definability
bridge. We never assert that arbitrary source formulas with auxiliary
unconstrained row symbols are represented by the finite row bundle. -/
structure LayerDomain where
  tableDef : ∀ (i : Nat),i≤n→Def A P Q 1 (fun xs=>evalUnary parity s (table n d i) (xs 0))
  branchDef : ∀ (i : Nat) (hi : i<n) (j : Fin (layerTests n d i).length) (z : M)
    (hroot : outside n d n parity s i (branchRoot n d n parity s j.val z)),
    Def A P Q 1 (fun xs=>branchOracle n d n parity s i hi j.val z hroot (xs 0))

theorem actualModelGraphRead {k : Nat} (p : PR k) (ts : Fin k→PALogic.Spec.PA.Term) (t : PALogic.Spec.PA.Term)
    (a : NEnv M) (ss : SEnv A P Q) :
    holds A (graph p ts t) a ss ↔ termEval A a t=eval p (fun j=>termEval A a (ts j)) :=
  (actualGraphRead parity s p ts t a ss).trans eq_comm

variable (L : LayerDomain n d parity s)
def tableSet (i : Nat) (hi : i≤n) : SetD :=
  ⟨evalUnary parity s (table n d i),L.tableDef i hi⟩
def tableAssignment (X : Nat) : SetD :=
  tableSet n d parity s L (min n ((X-1)/2)) (Nat.min_le_left _ _)

theorem levelName (i : Nat) : (Layers.level n d 1 i).I=1+2*i := by
  induction i with
  | zero=>rfl
  | succ i ih =>
    change (Layers.level n d 1 i).I+2=_
    omega

theorem tableValue (i : Nat) (hi : i≤n) :
    tableAssignment n d parity s L (Layers.level n d 1 i).I=tableSet n d parity s L i hi := by
  unfold tableAssignment
  have h : min n (((Layers.level n d 1 i).I-1)/2)=i := by
    rw [levelName n d i]
    omega
  simp only [h]

theorem nextName (i : Nat) :
    (Layers.bank n d i (Layers.level n d 1 i)).J=(Layers.level n d 1 (i+1)).I := rfl

/-- Read the literal PA address term using the already verified actual
PR graph derivation, rather than external arithmetic on model codes. -/
theorem addressRead (l : Layer) (k : Nat) (v : M) :
    tagValue A (l.ps.length+1) k v=at1 (Layers.address l k (.proj 0 : PR 1)) v := by
  let a : NEnv M := fun _=>v
  let ss : SEnv A P Q := emptySetEnv parity s
  have h : L2Logic.ACA0.Context.D (fun _=>False) [] (graph (.proj 0 : PR 1) (fun _=>.var 0) (.var 0)) := eqRefl _
  have q := Layers.address_graph l k h
  have hs := contextSound (modelPAWithPredicates parity s) (fun _ h=>False.elim h) q a ss (by simp)
  have he := (actualModelGraphRead n d parity s _ _ _ _ _).mp hs
  change tagValue A (l.ps.length+1) k v=_
  exact he

theorem modelHoldsSetCongr (B C : Nat→M→Prop) {k : Nat} (r : Relation k)
    (h : ∀ X∈r.setNames,∀ v,B X v↔C X v) (xs : Fin k→M) :
    modelHolds B r xs↔modelHolds C r xs := by
  induction r with
  | check=>rfl
  | mem X p=>exact h X (by simp [Relation.setNames]) _
  | imp a b ia ib=>
    rw [modelHolds,modelHolds,ia (fun X hx=>h X (List.mem_append_left _ hx)),
      ib (fun X hx=>h X (List.mem_append_right _ hx))]
  | neg a ia=>exact not_congr (ia h xs)
  | all a ia=>exact forall_congr' (fun y=>ia h _)

theorem testsLength (i : Nat) : (layerTests n d i).length=
    (Layers.bank n d i (Layers.level n d 1 i)).ps.length := by
  simp [layerTests,Layers.bank]

#print axioms addressRead
#print axioms tableValue
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
