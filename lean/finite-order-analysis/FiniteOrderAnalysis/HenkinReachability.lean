import FiniteOrderAnalysis.HenkinDefinableOrders

/-! Source-definable reachability via the intersection of all internally
coded closed sets. In particular any checked internal finite path is
included, without requiring standardness of its length. -/
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinReachability
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct
noncomputable section
variable {B : Base}

def Closed (B : Base) (R : Q B → Q B → Prop) (A : Nat) : Prop :=
  ∀ x y, Mem B A x → R x y → Mem B A y

def Reach (B : Base) (R : Q B → Q B → Prop) (x y : Q B) : Prop :=
  ∀ A, Mem B A x → Closed B R A → Mem B A y

def StrictReach (B : Base) (R : Q B → Q B → Prop) (x y : Q B) : Prop :=
  ∃ z, R x z ∧ Reach B R z y

theorem closedSeen {R : Q B → Q B → Prop} (hR : BinaryVisible B R)
    {Y : Type} {a : Y → Assign.Map} {A : Y → Nat} (hr : Rich a) (ha : Atom a .real A) :
    Form B.table a (fun y => Closed B R (A y)) := by
  apply allQ
  apply allQ
  have x := (Term.here B a).old (s:=.nat)
  have y := Term.here B (ext .nat a)
  exact Form.arr (memSeen ha.old.old x) (Form.arr (hR ((hr.next .nat).next .nat) x y) (memSeen ha.old.old y))

theorem reachSeen {R : Q B → Q B → Prop} (hR : BinaryVisible B R) : BinaryVisible B (Reach B R) := by
  intro Y a x y hr tx ty
  apply Form.every (s:=.real) (F:=fun A z => Mem B A (x z) → Closed B R A → Mem B A (y z)) B.enough
  have A := Atom.fresh .real a
  exact Form.arr (memSeen A tx.old) (Form.arr (closedSeen hR (hr.next .real) A) (memSeen A ty.old))

theorem strictReachSeen {R : Q B → Q B → Prop} (hR : BinaryVisible B R) : BinaryVisible B (StrictReach B R) := by
  intro Y a x y hr tx ty
  apply someQ
  exact Form.conj (hR (hr.next .nat) tx.old (Term.here B a))
    (reachSeen hR (hr.next .nat) (Term.here B a) ty.old)

theorem refl {R : Q B → Q B → Prop} (x : Q B) : Reach B R x x := fun _ h _ => h

theorem edge {R : Q B → Q B → Prop} {x y : Q B} (h : R x y) : Reach B R x y := fun _ hx hc => hc _ _ hx h

theorem trans {R : Q B → Q B → Prop} {x y z : Q B} (h : Reach B R x y) (g : Reach B R y z) : Reach B R x z :=
  fun A hx hc => g A (h A hx hc) hc

theorem casesReach {R : Q B → Q B → Prop} (hR : BinaryVisible B R)
    {x y : Q B} (h : Reach B R x y) : y=x ∨ StrictReach B R x y := by
  let P (v : Q B) := v=x ∨ StrictReach B R x v
  have vis : UnaryVisible B P := by
    intro Y a v hr tv
    exact Form.disj (same tv (Term.fixed hr x)) (strictReachSeen hR hr (Term.fixed hr x) tv)
  obtain ⟨A,hA⟩ := (unaryPredicate vis).comprehension B.enough
  have conv (v : Q B) : Mem B A v ↔ P v := by simpa only [Mem,lit_raw] using hA (raw v)
  have hc : Closed B R A := by
    intro u v hu huv
    apply (conv v).mpr
    rcases (conv u).mp hu with rfl|⟨z,hz,hr⟩
    · exact Or.inr ⟨v,huv,refl v⟩
    · exact Or.inr ⟨z,hz,trans hr (edge huv)⟩
  exact (conv y).mp (h A ((conv x).mpr (Or.inl rfl)) hc)

/-- A finite internally coded graph path gives source reachability.
This is actual source induction even when the length is nonstandard. -/
theorem runReach {R : Q B → Q B → Prop} {x y n : Q B} {G : Nat}
    (h : FiniteRun B R x G n) (hy : VGraph B G n y) : Reach B R x y := by
  intro A hx hc
  let P (i : Q B) := i≤n → ∀ z, VGraph B G i z → Mem B A z
  have hp : Predicate B P := by
    apply Form.arr (seenLe (Term.here B _) (Term.fixed (root.next .nat) n))
    apply allQ
    have hr := (root.next .nat).next .nat
    exact Form.arr (graphSeen (hr .real G) (Term.here B base).old (Term.here B _))
      (memSeen (hr .real A) (Term.here B _))
  have inv : ∀ i, P i := by
    apply inductionQ hp
    · intro _ z hz
      exact (h.1.2 _ _ _ hz h.2.1).symm ▸ hx
    · intro i ih hi z hz
      have ile : i≤n := le_trans (le_s _) hi
      obtain ⟨w,hw⟩ := h.1.1 i
      exact hc _ _ (ih ile w hw) (h.2.2 i w z (show i<n from hi) hw hz)
  exact inv n (le_refl _) y hy

#print axioms reachSeen
#print axioms casesReach
#print axioms runReach
end
end FiniteOrderAnalysis.HenkinReachability
