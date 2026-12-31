import FiniteOrderAnalysis.HenkinSetRecursion
import FiniteOrderAnalysis.HenkinReachability
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinLeastRows
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinSetRecursion
noncomputable section
variable {B : Base}

def Progressive (B : Base) (M : Q B→Prop) (r : Q B→Q B→Prop) (A : Nat) : Prop :=
  ∀ x, M x → (∀ y, M y → r y x → Mem B A y) → Mem B A x

/-- Leastness over every real of the actual named Henkin model. -/
def Least (B : Base) (M : Q B→Prop) (r : Q B→Q B→Prop) (x : Q B) : Prop :=
  M x ∧ ∀ A, Progressive B M r A → Mem B A x

theorem leastVis {M : Q B→Prop} {r : Q B→Q B→Prop}
    (m : UnaryVisible B M) (v : BinaryVisible B r) : UnaryVisible B (Least B M r) := by
  intro Y a x hr xt
  refine Form.conj (m hr xt) ?_
  apply Form.every (s:=.real) (F:=fun A y=>Progressive B M r A → Mem B A (x y)) B.enough
  have hA := Atom.fresh .real a
  apply Form.arr _ (memSeen hA xt.old)
  apply allQ
  have ut := Term.here B (ext .real a)
  apply Form.arr (m ((hr.next _).next _) ut)
  apply Form.arr _ (memSeen hA.old ut)
  apply allQ
  have vt := Term.here B (ext .nat (ext .real a))
  exact Form.arr (m (((hr.next _).next _).next _) vt)
    (Form.arr (v (((hr.next _).next _).next _) vt ut.old) (memSeen hA.old.old vt))

theorem leastClosed {M : Q B→Prop} {r : Q B→Q B→Prop} {x : Q B}
    (m : M x) (h : ∀ y, M y → r y x → Least B M r y) : Least B M r x :=
  ⟨m,fun A prog=>prog x m (fun y my hy=>(h y my hy).2 A prog)⟩

theorem leastInduction {M P : Q B→Prop} {r : Q B→Q B→Prop}
    (v : UnaryVisible B P)
    (prog : ∀ x, M x → (∀ y, M y → r y x → P y) → P x)
    {x : Q B} (h : Least B M r x) : P x := by
  obtain ⟨A,hA⟩ := (unaryPredicate v).comprehension B.enough
  have cv (u : Q B) : Mem B A u ↔ P u := by simpa only [Mem,lit_raw] using hA (raw u)
  have hP : Progressive B M r A :=
    fun u hu ih=>(cv u).mpr (prog u hu (fun y hy hlt=>(cv y).mp (ih y hy hlt)))
  exact (cv x).mp (h.2 A hP)

/-- Visibility of least closure with an actual variable coded history
and stage number. The outer real quantifier is legitimate already in
the second-order model, not a free external higher-order family. -/
theorem rowVisible {M : Nat→Q B→Q B→Prop} {r : Q B→Q B→Prop}
    (m : RowVisible B M) (v : BinaryVisible B r) :
    RowVisible B (fun G i x=>Least B (M G i) r x) := by
  intro Y a G i x hr gt it xt
  refine Form.conj (m hr gt it xt) ?_
  apply Form.every (s:=.real) (F:=fun A y=>Progressive B (M (G y) (i y)) r A → Mem B A (x y)) B.enough
  have hA := Atom.fresh .real a
  apply Form.arr _ (memSeen hA xt.old)
  apply allQ
  have ut := Term.here B (ext .real a)
  apply Form.arr (m ((hr.next _).next _) gt.old.old it.old.old ut)
  apply Form.arr _ (memSeen hA.old ut)
  apply allQ
  have vt := Term.here B (ext .nat (ext .real a))
  exact Form.arr (m (((hr.next _).next _).next _) gt.old.old.old it.old.old.old vt)
    (Form.arr (v (((hr.next _).next _).next _) vt ut.old) (memSeen hA.old.old vt))

theorem rowLocal {M : Nat→Q B→Q B→Prop} {r : Q B→Q B→Prop}
    (m : Local B M) : Local B (fun G i x=>Least B (M G i) r x) := by
  intro G H i h x
  have eq := m G H i h
  have pr (A : Nat) : Progressive B (M G i) r A ↔ Progressive B (M H i) r A := by
    constructor
    · intro p u hu ih
      exact p u ((eq _).mpr hu) (fun y hy hlt=>ih y ((eq _).mp hy) hlt)
    · intro p u hu ih
      exact p u ((eq _).mp hu) (fun y hy hlt=>ih y ((eq _).mpr hy) hlt)
  exact ⟨fun h=>⟨(eq _).mp h.1,fun A pa=>h.2 A ((pr A).mpr pa)⟩,
    fun h=>⟨(eq _).mpr h.1,fun A pa=>h.2 A ((pr A).mp pa)⟩⟩

/-- A single coded real supplies all internal finite-index inductive
rows, with simultaneous correctness. -/
theorem rowBank {M : Nat→Q B→Q B→Prop} {r : Q B→Q B→Prop}
    (m : RowVisible B M) (loc : Local B M) (v : BinaryVisible B r) :
    ∃ G, ∀ i x, VGraph B G i x ↔ Least B (M G i) r x :=
  setRecursion (rowVisible m v) (rowLocal loc)

/-- The genuine ω row is obtained by one further full comprehension
from the already constructed entire finite bank. -/
theorem topRow {M : Q B→Prop} {r : Q B→Q B→Prop} (m : UnaryVisible B M)
    (v : BinaryVisible B r) : ∃ A, ∀ x, Mem B A x ↔ Least B M r x := by
  obtain ⟨A,hA⟩ := (unaryPredicate (leastVis m v)).comprehension B.enough
  exact ⟨A,fun x=>by simpa only [Mem,lit_raw] using hA (raw x)⟩

#print axioms leastInduction
#print axioms rowBank
#print axioms topRow
end
end FiniteOrderAnalysis.HenkinLeastRows
