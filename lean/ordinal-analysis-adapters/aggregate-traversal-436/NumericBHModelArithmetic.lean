import NumericBHLegal
import TraversalPathReceipt
import NativeTreeFieldsModel

/-! Exact arithmetic interfaces for the actual indexed BH codes in an
arbitrary PRA model. These lemmas do not use the standard-model
ordinary ordinal interpretation. Reconstructed after workspace reset. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk.OrderSemantic.ModelAddress
open Aperture.Bridge Aperture.Code Aperture.PRA
open FiniteTrace.PRCourse
open NativeLongAsk.FinitePlan.Numeric
variable {M : Type} [Ops M] [Model M]
local notation "Z" => (Z:M)
local notation "O" => (O:M)

def legalM (g n : Nat) (a : M) := at1 (bhLegalPR g n) a
def lessM (a b : M) := at2 bhComparePR a b
def labelM (a : M) := F (P a)
def argsM (a : M) := G (P a)

theorem legalCourse (g n : Nat) (a : M) :
    legalM g n a=courseM (bhLegalStep g n) a := rfl

theorem lessCourse (a b : M) : lessM a b=courseM bhCompareStep (pairN a b) := by
  unfold lessM bhComparePR at2
  rw [oneE,pairE,Equations.proj,Equations.proj]
  rfl

theorem labelEval {n : Nat} (p : PR n) (xs : Fin n→M) :
    eval (nodeLabel p) xs=labelM (eval p xs) := by
  unfold nodeLabel labelM;rw [oneE,oneE,predE,fE]

theorem argsEval {n : Nat} (p : PR n) (xs : Fin n→M) :
    eval (nodeChildren p) xs=argsM (eval p xs) := by
  unfold nodeChildren argsM;rw [oneE,oneE,predE,gE]

theorem tupleLookupModel (i w : M) : at2 tupleLookup i w=Packed.Rows.slot i w := by
  unfold tupleLookup at2 Packed.Rows.slot Packed.Rows.drop
  rw [headE,twoE,iterE,Equations.proj,Equations.proj]
  rfl

theorem tupleLookupEval {n : Nat} (i w : PR n) (xs : Fin n→M) :
    eval (two tupleLookup i w) xs=Packed.Rows.slot (eval i xs) (eval w xs) := by
  rw [twoE,tupleLookupModel]

theorem dropLe (i w : M) : Packed.Rows.drop i w≤ₚ w := by
  refine Model.induction (fun i=>Packed.Rows.drop i w≤ₚ w)
    (by unfold Packed.Rows.drop LEq;pra_matrix) ?_ ?_ i
  · rw [Packed.Rows.dropZ];exact leR _
  · intro j ih
    rw [Packed.Rows.dropS]
    by_cases h:Packed.Rows.drop j w=Z
    · rw [h]
      have e : Packed.tail (Z:M)=Z := by unfold Packed.tail;rw [predZ,Packed.sndZ]
      rw [e];exact leZ _
    · exact leTrans (leTrans (leStep _) (Packed.Rows.shortTail h)) ih

theorem slotLe (i w : M) : Packed.Rows.slot i w≤ₚ w := by
  unfold Packed.Rows.slot
  have h:=dropLe i w
  by_cases e:Packed.Rows.drop i w=Z
  · rw [e]
    have hz : Packed.head (Z:M)=Z := by unfold Packed.head;rw [predZ,Packed.fstZ]
    rw [hz];exact leZ _
  · have h' := Packed.consHeadGrows (Packed.head (Packed.Rows.drop i w)) (Packed.tail (Packed.Rows.drop i w))
    rw [Packed.Rows.consDecode e] at h'
    exact leTrans (leTrans (leStep _) h') h

theorem nodeSlotLt {a i : M} (ha:a≠Z) (_hi:i<ₚ Packed.Rows.width (argsM a)) :
    Packed.Rows.slot i (argsM a)<ₚ a := by
  have h := sndSmall (F (P a)) (G (P a))
  rw [show pairN (F (P a)) (G (P a))=P a from Packed.decodePair _] at h
  have qa : S (argsM a)≤ₚ a := by
    have e : S (argsM a)≤ₚ S (P a) := leSucc h
    rw [pos ha] at e
    exact e
  exact leTrans (leSucc (slotLe i (argsM a))) qa

theorem pairSumStrict {a b c d : M} (h : a⊕ₚ b<ₚ c⊕ₚ d) : pairN a b<ₚ pairN c d := by
  have hsum : tri (S (a⊕ₚ b))≤ₚ tri (c⊕ₚ d) := triMono h
  have hb : b≤ₚ a⊕ₚ b := leParts' _ _
  unfold pairN LTh
  rw [←addS]
  have h₁ := leAddLeft (tri (a⊕ₚ b)) (leSucc hb)
  have e : tri (a⊕ₚ b)⊕ₚ S (a⊕ₚ b)=tri (S (a⊕ₚ b)) := by rw [triS,addS]
  rw [e] at h₁
  exact leTrans (leTrans h₁ hsum) (leParts _ _)

theorem earlierZeroIff (p : PR 2) (n q : M) :
    earlier p n q=Z ↔ ∀ i,i<ₚ n→at2 p i q≠O := by
  refine ⟨earlierSound _ _ _,?_⟩
  intro h
  refine Model.induction (fun i=>i≤ₚ n→earlier p i q=Z)
    (by unfold earlier LEq;pra_matrix) ?_ ?_ n (leR _)
  · intro _;exact earlierZero _ _
  · intro j ih hj
    rw [earlierStep,ite_eq_left (ih (leTrans (leStep _) hj)),ite_eq_right (h j hj)]

theorem earlierBit (p : PR 2) (n q : M) : earlier p n q=Z∨earlier p n q=O := by
  refine Model.induction (fun i=>earlier p i q=Z∨earlier p i q=O) (by unfold earlier;pra_matrix) ?_ ?_ n
  · exact .inl (earlierZero _ _)
  · intro j ih
    rw [earlierStep]
    split
    · split <;> simp
    · exact .inr rfl

theorem earlierOneIff (p : PR 2) (n q : M) :
    earlier p n q=O ↔ ∃ i,i<ₚ n∧at2 p i q=O := by
  constructor
  · intro e
    apply Classical.byContradiction
    intro h
    have z := (earlierZeroIff _ _ _).mpr (fun i hi he=>h ⟨i,hi,he⟩)
    exact Equations.nz _ (e.symm.trans z)
  · rintro ⟨i,hi,he⟩
    rcases earlierBit p n q with h|h
    · exact False.elim (earlierSound _ _ _ h i hi he)
    · exact h

#print axioms nodeSlotLt
#print axioms pairSumStrict
#print axioms earlierOneIff
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH

