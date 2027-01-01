import L2Logic.ACA0Theory
import PALogic.PAControls

/-! Proof-target erasure into the actual PA Hilbert calculus. This
interprets the second sort as the singleton empty-set domain. It does
NOT validate comprehension; any source proof using that axiom must
be rejected rather than replayed by this interpretation. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.PAOnly
open L2Logic.L2 PALogic.Spec PALogic.Spec.PA

def erase : L2.Form → PALogic.Spec.PA.Form
  | .eq t u => .eq t u
  | .lt t u => .lt t u
  | .mem _ _ => .bot
  | .imp p q => .imp (erase p) (erase q)
  | .neg p => .neg (erase p)
  | .all0 x p => .all x (erase p)
  | .all1 _ p => erase p

@[simp] theorem eraseOfPA (p : PALogic.Spec.PA.Form) : erase (ofPA p)=p := by
  induction p <;> simp_all [erase,ofPA]

theorem eraseFree (p : L2.Form) : ∀ x∈(erase p).freeVars,x∈p.freeNumVars := by
  induction p with
  | eq | lt => exact fun _ h=>h
  | mem => simp [erase,PALogic.Spec.PA.Form.bot,PALogic.Spec.PA.Form.freeVars,Term.vars]
  | imp p q ih jh =>
    intro x h;rcases List.mem_append.mp h with h|h
    · exact List.mem_append.mpr (.inl (ih x h))
    · exact List.mem_append.mpr (.inr (jh x h))
  | neg p ih => exact ih
  | all0 y p ih =>
    intro x h
    have e := List.mem_filter.mp h
    exact List.mem_filter.mpr ⟨ih x e.1,e.2⟩
  | all1 y p ih => exact ih

theorem eraseSafe (x : Nat) (s : Term) (p : L2.Form) (h : SafeSubst0 x s p) : SafeSubst x s (erase p) := by
  induction p with
  | eq | lt | mem => trivial
  | imp p q ih jh => exact ⟨ih h.1,jh h.2⟩
  | neg p ih => exact ih h
  | all0 y p ih => exact h.imp id (fun ⟨a,b⟩=>⟨a,ih b⟩)
  | all1 y p ih => exact ih h

@[simp] theorem eraseSub0 (p : L2.Form) (x : Nat) (s : Term) : erase (p.subst0 x s)=(erase p).subst x s := by
  induction p with
  | eq | lt | mem => rfl
  | imp p q ih jh => simp [L2.Form.subst0,erase,PALogic.Spec.PA.Form.subst,ih,jh]
  | neg p ih => simp [L2.Form.subst0,erase,PALogic.Spec.PA.Form.subst,ih]
  | all0 y p ih => by_cases h:y=x <;> simp [L2.Form.subst0,erase,PALogic.Spec.PA.Form.subst,h,ih]
  | all1 y p ih => exact ih

@[simp] theorem eraseSub1 (p : L2.Form) (X Y : Nat) : erase (p.subst1 X Y)=erase p := by
  induction p with
  | eq | lt | mem => rfl
  | imp p q ih jh => simp [L2.Form.subst1,erase,ih,jh]
  | neg p ih => simp [L2.Form.subst1,erase,ih]
  | all0 y p ih => simp [L2.Form.subst1,erase,ih]
  | all1 Z p ih => by_cases h:Z=X <;> simp [L2.Form.subst1,erase,h,ih]

def Axiom (p : L2.Form) : Prop := PALogic.Spec.PA.Derives (erase p)
namespace Axiom
open PALogic.PAControls

theorem k1 (p q : L2.Form) : Axiom (.imp p (.imp q p)) := PALogic.Spec.PA.Derives.k1 ..
theorem k2 (p q r : L2.Form) : Axiom (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r))) := PALogic.Spec.PA.Derives.k2 ..
theorem k3 (p q : L2.Form) : Axiom (.imp (.imp (.neg q) (.neg p)) (.imp p q)) := PALogic.Spec.PA.Derives.k3 ..
theorem all0Dist (x : Nat) (p q : L2.Form) : Axiom (.imp (.all0 x (.imp p q)) (.imp (.all0 x p) (.all0 x q))) := PALogic.Spec.PA.Derives.allDist ..
theorem all0Vacuous (x : Nat) (p : L2.Form) (h : x∉p.freeNumVars) : Axiom (.imp p (.all0 x p)) :=
  PALogic.Spec.PA.Derives.allVacuous _ _ (fun e=>h (eraseFree _ _ e))
theorem all0Elim (x : Nat) (t : Term) (p : L2.Form) (h : SafeSubst0 x t p) : Axiom (.imp (.all0 x p) (p.subst0 x t)) := by
  unfold Axiom;change PA.Derives (.imp (.all x (erase p)) (erase (p.subst0 x t)))
  rw [eraseSub0];exact .allElim _ _ _ (eraseSafe _ _ _ h)
theorem all1Dist (X : Nat) (p q : L2.Form) : Axiom (.imp (.all1 X (.imp p q)) (.imp (.all1 X p) (.all1 X q))) := imp_id _
theorem all1Vacuous (X : Nat) (p : L2.Form) (_h : X∉p.freeSetVars) : Axiom (.imp p (.all1 X p)) := imp_id _
theorem all1Elim (X Y : Nat) (p : L2.Form) (_h : SafeSubst1 X Y p) : Axiom (.imp (.all1 X p) (p.subst1 X Y)) := by
  unfold Axiom;change PA.Derives (.imp (erase p) (erase (p.subst1 X Y)))
  rw [eraseSub1];exact imp_id _
theorem eqRefl (t : Term) : Axiom (.eq t t) := PALogic.Spec.PA.Derives.eqRefl _
theorem eqSubst (x : Nat) (t u : Term) (p : L2.Form) (ht : SafeSubst0 x t p) (hu : SafeSubst0 x u p) :
    Axiom (.imp (.eq t u) (.imp (p.subst0 x t) (p.subst0 x u))) := by
  unfold Axiom;change PA.Derives (.imp (.eq t u) (.imp (erase (p.subst0 x t)) (erase (p.subst0 x u))))
  rw [eraseSub0,eraseSub0];exact .eqSubst _ _ _ _ (eraseSafe _ _ _ ht) (eraseSafe _ _ _ hu)
theorem pa1 (t : Term) : Axiom (.neg (.eq (.succ t) .zero)) := PALogic.Spec.PA.Derives.pa1 _
theorem pa2 (t u : Term) : Axiom (.imp (.eq (.succ t) (.succ u)) (.eq t u)) := PALogic.Spec.PA.Derives.pa2 ..
theorem pa3 (t : Term) : Axiom (.eq (.add t .zero) t) := PALogic.Spec.PA.Derives.pa3 _
theorem pa4 (t u : Term) : Axiom (.eq (.add t (.succ u)) (.succ (.add t u))) := PALogic.Spec.PA.Derives.pa4 ..
theorem pa5 (t : Term) : Axiom (.eq (.mul t .zero) .zero) := PALogic.Spec.PA.Derives.pa5 _
theorem pa6 (t u : Term) : Axiom (.eq (.mul t (.succ u)) (.add (.mul t u) t)) := PALogic.Spec.PA.Derives.pa6 ..
theorem ltZero (t : Term) : Axiom (.neg (.lt t .zero)) := PALogic.Spec.PA.Derives.ltZero _
theorem ltSucc (t u : Term) : Axiom (.iff (.lt t (.succ u)) (.or (.lt t u) (.eq t u))) := PALogic.Spec.PA.Derives.ltSucc ..
theorem ind (x : Nat) (p : L2.Form) (_h : IsArith p) (h0 : SafeSubst0 x .zero p) (hs : SafeSubst0 x (.succ (.var x)) p) : Axiom (L2.inductionAx x p) := by
  unfold Axiom L2.inductionAx;change PA.Derives (.imp (erase (p.subst0 x .zero)) (.imp (.all x (.imp (erase p) (erase (p.subst0 x (.succ (.var x)))))) (.all x (erase p))))
  rw [eraseSub0,eraseSub0];exact .ind _ _ (eraseSafe _ _ _ h0) (eraseSafe _ _ _ hs)
end Axiom

/-- Extra axioms are universally supplied as actual PA theorems, rather
than free contextual assumptions that would invalidate generalization. -/
def Derives (T : L2.Form→Prop) (p : L2.Form) : Prop :=
    (∀ q, T q→PALogic.Spec.PA.Derives (erase q)) → PALogic.Spec.PA.Derives (erase p)
namespace Derives

theorem ax {T : L2.Form→Prop} {p : L2.Form} (d : Axiom p) : Derives T p := fun _=>d
theorem extra {T : L2.Form→Prop} {p : L2.Form} (d : T p) : Derives T p := fun h=>h p d
theorem mp {T : L2.Form→Prop} {p q : L2.Form} (d : Derives T (.imp p q)) (a : Derives T p) : Derives T q := fun h=>.mp (d h) (a h)
theorem gen0 {T : L2.Form→Prop} (x : Nat) {p : L2.Form} (d : Derives T p) : Derives T (.all0 x p) := fun h=>.gen x (d h)
theorem gen1 {T : L2.Form→Prop} (_X : Nat) {p : L2.Form} (d : Derives T p) : Derives T (.all1 _X p) := d
end Derives

#print axioms Axiom.ind
#print axioms Derives.gen0
end L2Logic.PAOnly
