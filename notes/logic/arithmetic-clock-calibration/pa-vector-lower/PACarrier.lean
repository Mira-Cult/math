import PATunnel
/-! Move a literal old TI instance through the three-slot interface.
The receiving predicate has two presentations, at slots 20,21. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary.Fib

namespace Remap

abbrev box (A : Ports) (i : Nat) := (M (V i)).read A
abbrev meet (A : Ports) (i : Nat) := (box A 20).subst 20 (V i)

abbrev contact (k : Nat) (p : PA.Form) (i : Nat) :=
  lift (Port (V 21) (V i) .zero (peg k p))
abbrev supply (A : Ports) (k : Nat) (p : PA.Form) : Form :=
  .imp (.all 21 (.imp (contact k p 20) (box A 21))) (box A 20)
abbrev request (A : Ports) (k : Nat) (p : PA.Form) : Form :=
  .imp (route k k (k+1) p) (meet A k)
abbrev bridge (A : Ports) (k : Nat) (p : PA.Form) : Form :=
  .imp (.all k (request A k p)) (meet A (k+1))

structure Ready (A : Ports) (k : Nat) (p : PA.Form) : Prop where
  lo : 66 < k
  mem : above 2 p
  free : Clean p
  room : scope (box A 20) ≤ k
  next : scope (box A 21) ≤ k
  tap : ∀ i, (Axis (V 21) (V i)).read A = contact k p i

theorem kept {i x : Nat} {s t : Term} {p : Form}
    (g : SafeSubst x t p) : SafeSubst x t (p.subst i s) := by
  induction p with
  | all y p a =>
    rw [Form.subst]; split
    · exact g
    · exact g.imp_right (fun u => ⟨u.1,a u.2⟩)
  | imp _ _ a b => exact ⟨a g.1,b g.2⟩
  | neg _ a => exact a g
  | _ => trivial

theorem forBox (A : Ports) (i : Nat) (j : Nat) (w : j=20 ∨ j=21) :
    SafeSubst i (V j) (box A 20) := by
  rcases w with rfl|rfl
  all_goals
    apply F.cleared _ _ _ (by decide)
    simp [M,Closed,Visitors,AllIn,C,P,B,F.room,Term.vars,V]

theorem box20 (A : Ports) : meet A 20 = box A 20 :=
  (F.put A 20 (by decide) (V 20) (M (V 20))).symm

theorem box21 (A : Ports) : meet A 21 = box A 21 :=
  (F.put A 20 (by decide) (V 21) (M (V 20))).symm

theorem box21_id (A : Ports) (u : Term) : (box A 21).subst 20 u = box A 21 :=
  (F.put A 20 (by decide) u (M (V 21))).symm

variable {A : Ports} {k : Nat} {p : PA.Form} (v : Ready A k p)
include v

theorem feed : SafeSubst 20 (V (k+1)) (supply A k p) := by
  have l := v.lo
  refine ⟨.inr ⟨by simp [Term.vars]; omega,?_,safeBasic v.next ?_⟩,
    safeBasic v.room ?_⟩
  · rw [contact,lift_safe]
    have h := highSafe (highWire k 64 65 v.mem) 20 (V (k+1)) (by simp [Term.vars])
    simp [Port,PA.Form.ex,PA.Form.and,peg,PA.SafeSubst,V,Term.vars,h] <;> omega
  all_goals simp [high,Term.vars]

theorem feedOnce :
    (supply A k p).subst 20 (V (k+1)) =
      .imp (.all 21 (.imp (contact k p (k+1)) (box A 21))) (meet A (k+1)) := by
  have e : (contact k p 20).subst 20 (V (k+1)) = contact k p (k+1) := by
    rw [←v.tap,←v.tap]
    exact (F.put A 20 (by decide) (V (k+1)) (Axis (V 21) (V 20))).symm
  simp only [Form.subst,show (21:Nat)≠20 by decide,↓reduceIte,e,box21_id]

theorem back :
    (meet A (k+1)).subst (k+1) (V 20) = box A 20 := by
  rw [meet,composed _ _ v.room (by omega)]
  simp only [Term.subst,↓reduceIte]
  exact box20 A

theorem ask : SafeSubst k (V 21) (request A k p) :=
  ⟨safeWire k _ v.mem k (by have := v.lo;omega),kept (forBox A k 21 (.inr rfl))⟩

theorem askOnce :
    (request A k p).subst k (V 21) =
      .imp (route k 21 (k+1) p) (box A 21) := by
  rw [request,Form.subst,replaceWire _ _ v.mem 21 (Nat.lt_add_of_pos_right (by decide)),
    meet,composed _ _ v.room (Nat.le_refl _)]
  simp only [Term.subst,show k+1 ≠ k by omega,↓reduceIte]
  exact congrArg _ (box21 A)


theorem received21 : 21 ∉ (Form.all k (request A k p)).freeVars := by
  have l := v.lo
  have u : 21 ∉ (route k k (k+1) p).freeVars := by
    rw [route,lift_free,same]
    intro x
    obtain ⟨i,_,w⟩ := freeExpr x
    unfold vars at w
    omega
  have b : 21 ∉ (meet A k).freeVars := by
    intro s
    exact F.ignore A 21 (by decide) (M (V 20)) (by decide)
      (freeSub _ s (by simp [Term.vars];omega))
  simp only [Form.freeVars,List.mem_filter,List.mem_append] at *
  grind

omit v in
theorem freshLow : 21 ∉ (Form.all 20 (supply A k p)).freeVars := by
  have b := F.ignore A 21 (by decide) (M (V 20)) (by decide)
  simp only [Form.freeVars,List.mem_filter,List.mem_append] at *
  grind

theorem freshHigh : k+1 ∉ (Form.all 20 (supply A k p)).freeVars := by
  have l := v.lo
  have a := absent v.next (Nat.le_succ k)
  have b := absent v.room (Nat.le_succ k)
  have q : k+1 ∉ (contact k p 20).freeVars := by
    have c : k+1 ∉ (peg k p).freeVars := fun w => by have := pegClean k v.free _ w;omega
    simp [contact,Port,PA.Form.freeVars,PA.Form.ex,PA.Form.and,Term.vars,V,c] <;> omega
  simp only [Form.freeVars,List.mem_filter,List.mem_append] at *
  grind


open Ordinary

def notify (v : Ready A k p) :
    Cert (.imp (.all 20 (supply A k p)) (.all (k+1) (bridge A k p))) := by
  let T := Form.all 20 (supply A k p)
  let R := Form.all k (request A k p)
  let G := [R,T]
  have here : At G R := newest _ _
  have q : At G (.imp (route k 21 (k+1) p) (box A 21)) := by
    rw [←askOnce v]
    exact app (give _ (.allElim _ _ _ (ask v))) here
  have z := tunnel v.mem v.free v.lo
  let D := contact k p (k+1)
  have t : At G (.all 21 (.imp D (box A 21))) :=
    introAll 21 ⟨received21 v,freshLow,trivial⟩
      (packed D (app (weak _ q) (app (give _ z) (newest D G))))
  have non : At G (meet A (k+1)) := by
    let f := app (give G (.allElim _ _ _ (feed v))) (weak R (newest T []))
    rw [feedOnce v] at f
    exact app f t
  exact packed T (introAll (G:=[T]) (k+1) ⟨freshHigh v,trivial⟩ (packed R non))

def seed (v : Ready A k p) (d : Cert (TI p)) : Cert (AxisTI.read A) := by
  let T := Form.all 20 (supply A k p)
  have z : Cert (.imp (.all (k+1) (bridge A k p)) (.all (k+1) (meet A (k+1)))) := by
    let s := reprove v.room d
    simp only [TI,repl,arithmetic] at s
    unfold bridge request route
    rw [same]
    exact s
  have a : At [T] (.all (k+1) (meet A (k+1))) :=
    app (give _ z) (app (give _ (notify v)) (newest T []))
  have b : At [T] (box A 20) := by
    rw [←back v]
    exact app (give _ (.allElim _ _ _ (kept (forBox A (k+1) 20 (.inl rfl))))) a
  have c : 20 ∉ T.freeVars := by simp [T,Form.freeVars]
  have t : Cert (.imp T (.all 20 (box A 20))) := packed _ (introAll (G:=[T]) 20 ⟨c,trivial⟩ b)
  change Cert (.imp (.all 20 (.imp (.all 21 (.imp ((Axis (V 21) (V 20)).read A)
    (box A 21))) (box A 20))) (.all 20 (box A 20)))
  rw [v.tap]
  exact t

def up (v : Ready A k p) (d : Cert (TI p)) : Cert (TI (edge A)) :=
  climb _ (seed v d)

#print axioms up

end Remap
end PALogic.Spec.PA.Unary.Fib
