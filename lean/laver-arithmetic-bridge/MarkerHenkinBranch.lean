import NativeFormulaCompiler
import MarkerScanPrefix

namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula Aperture.MarkerAddress
open Aperture.MarkerAddress.Model (ck ckAt)
noncomputable section
variable {B : Base}

theorem praLeBridge (a b : Q B) : Aperture.PRA.LEq a b ↔ a ≤ b := by
  unfold Aperture.PRA.LEq
  rw [praZero]
  change a-b=0 ↔ a ≤ b
  exact sub_is_zero

def qval (G : Nat) (h : Single B.table G) (i : Q B) : Q B :=
  Numerics.lit B (Classical.choose (h.1 (raw i)))

theorem qvalRecord (G : Nat) (h : Single B.table G) (i : Q B) :
    qrecord B G i (qval G h i) := by
  unfold qval
  have hv := Classical.choose_spec (h.1 (raw i))
  have ht := (qrecordNamed B G _ _).mpr hv
  rwa [lit_raw] at ht

theorem qvalUnique (G : Nat) (h : Single B.table G) (i x : Q B)
    (hx : qrecord B G i x) : x = qval G h i := by
  have hv := qvalRecord G h i
  unfold qrecord at hx hv
  have he := h.2 _ _ _ ⟨hx,hv⟩
  have e : Numerics.lit B (raw x) = Numerics.lit B (raw (qval G h i)) := lit_eq.mpr he
  simpa only [lit_raw] using e

theorem qvalStep (G : Nat) (ord : PR 2) (h : Chain B.table ord G) (i : Q B) :
    Aperture.PRA.at2 ord (qval G h.1 (Numerics.S i)) (qval G h.1 i) = Aperture.PRA.O := by
  have hi := qvalRecord G h.1 i
  unfold qrecord at hi
  obtain ⟨u,hu,hu'⟩ := graphStep B G ord h (raw i) (raw (qval G h.1 i)) hi
  rw [lit_raw] at hu'
  have hu'' : qrecord B G (Numerics.S i) (Numerics.lit B u) := by
    rw [← lit_raw i,← lit_next]
    exact (qrecordNamed B G _ _).mpr hu
  rw [qvalUnique G h.1 _ _ hu''] at hu'
  exact hu'

/-- A definable test of the graph's value at a witnessed numerical
argument; the value itself need not be a primitive-recursive term. -/
theorem witnessedQVal {Y : Type} {a : Y → Assign.Map}
    {i : Y → Q B} {P : Y → Q B → Prop}
    (rich : Rich a) (G : Nat) (h : Single B.table G) (ti : Term a i)
    (hp : Form B.table (ext .nat a) (fun z => P z.2 (Numerics.lit B z.1))) :
    Form B.table a (fun y => P y (qval G h (i y))) := by
  have w : Form B.table a (fun y => ∃ x : Q B, qrecord B G (i y) x ∧ P y x) := by
    apply someQ
    exact Form.conj (witnessedRecord (fun t n => (rich t n).old) G ti.old (Term.here B _)) hp
  refine w.iffOf (fun y => ⟨?_,?_⟩)
  · rintro ⟨x,hx,hh⟩
    rwa [qvalUnique G h _ _ hx] at hh
  · intro e
    exact ⟨_,qvalRecord G h _,e⟩

theorem termPRA1 {Y : Type} {a : Y → Assign.Map} {f : Y → Q B}
    (p : PR 1) (u : Term a f) : Term a (fun y => Aperture.PRA.at1 p (f y)) :=
  Term.one p u

theorem termPRA2 {Y : Type} {a : Y → Assign.Map} {f g : Y → Q B}
    (p : PR 2) (u : Term a f) (v : Term a g) :
    Term a (fun y => Aperture.PRA.at2 p (f y) (g y)) :=
  Term.two p u v

theorem witnessLe {Y : Type} {a : Y → Assign.Map} {f g : Y → Q B}
    (u : Term a f) (v : Term a g) : Form B.table a (fun y => f y ≤ g y) :=
  seenLe u v

theorem witnessLt {Y : Type} {a : Y → Assign.Map} {f g : Y → Q B}
    (u : Term a f) (v : Term a g) : Form B.table a (fun y => f y < g y) :=
  seenLt u v

theorem witnessRaw {Y : Type} {a : Y → Assign.Map} {f : Y → Q B}
    (u : Term a f) : Term a (fun y => rawN (f y)) := by
  have h : Term a (fun y => Aperture.PRA.at1 (sub (.proj 0) (constantPR 2)) (f y)) := termPRA1 _ u
  have e (x : Q B) : Aperture.PRA.at1 (sub (.proj 0) (constantPR 2)) x = rawN x := by
    unfold Aperture.PRA.at1 rawN
    rw [Aperture.PRA.subE,Aperture.PRA.Equations.proj,Aperture.MarkerAddress.Model.constModel]
    rfl
  simpa only [e] using h

theorem witnessWidth {Y : Type} {a : Y → Assign.Map} {f : Y → Q B}
    (u : Term a f) : Term a (fun y => Aperture.PRA.Rows.width (f y)) := by
  have h := termPRA1 Aperture.PRA.Rows.widthCode u
  exact h

theorem witnessSlot {Y : Type} {a : Y → Assign.Map} {f g : Y → Q B}
    (u : Term a f) (v : Term a g) :
    Term a (fun y => Aperture.PRA.Rows.slot (f y) (g y)) := by
  have h := termPRA2 rowPR u v
  have e (x y : Q B) : Aperture.PRA.at2 rowPR x y = Aperture.PRA.Rows.slot x y := rowModel x y
  simpa only [e] using h

def IsPrefix (p w : Q B) : Prop :=
  Aperture.PRA.Rows.width p ≤ Aperture.PRA.Rows.width w ∧
    ∀ j, j < Aperture.PRA.Rows.width p → Aperture.PRA.Rows.slot j p = Aperture.PRA.Rows.slot j w

theorem witnessPrefix {Y : Type} {a : Y → Assign.Map} {f g : Y → Q B}
    (u : Term a f) (v : Term a g) :
    Form B.table a (fun y => IsPrefix (f y) (g y)) := by
  apply Form.conj
  · exact witnessLe (witnessWidth u) (witnessWidth v)
  · apply allQ
    apply Form.arr
    · exact witnessLt (Term.here B _) (witnessWidth u.old)
    · exact same (witnessSlot (Term.here B _) u.old) (witnessSlot (Term.here B _) v.old)

theorem prefixNil (w : Q B) : IsPrefix Aperture.PRA.Z w := by
  unfold IsPrefix
  rw [Aperture.PRA.Rows.widthNil,praZero]
  exact ⟨zero_le _,fun j hj => False.elim (no_lt_zero _ hj)⟩

theorem tailInduction (P : Q B → Prop) (hp : Predicate B P) (n : Q B)
    (hn : P n) (hs : ∀ i, n ≤ i → P i → P (Numerics.S i)) :
    ∀ i, n ≤ i → P i := by
  have form : Predicate B (fun i => n ≤ i → P i) := by
    apply Form.arr
    · exact witnessLe (Term.fixed (root.next _) n) (Term.here B _)
    · exact hp
  intro i
  refine inductionQ form ?_ ?_ i
  · intro e
    have eq := le_antisymm e (zero_le n)
    rwa [← eq]
  · intro j ih hj
    rcases trichotomy n (Numerics.S j) with e|e|e
    · exact hs j (le_of_lt_s e) (ih (le_of_lt_s e))
    · rwa [← e]
    · exact False.elim (not_lt hj e)

theorem leastWitness (P : Q B → Prop) (hp : Predicate B P) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, y < x → ¬ P y := by
  classical
  by_cases hmin : ∃ x, P x ∧ ∀ y, y < x → ¬ P y
  · exact hmin
  exfalso
  have no : ∀ x, ¬ P x := by
    apply strongQ (P:=fun x => ¬ P x) (Form.neg hp)
    intro x hi hx
    exact hmin ⟨x,hx,hi⟩
  exact (no _ h.choose_spec)

#print axioms qvalStep
#print axioms witnessPrefix
#print axioms leastWitness
end
end NativeLongAsk.FinitePlan.Numeric
