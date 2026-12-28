import GradedClocks.Internal.ApertureTierFrame

/-! Enter an abstract set binder. Its two runtime methods occupy slots
one and zero. Only same-grade logical names advance; all old physical
addresses advance by two, preserving their actual values. -/
namespace Aperture.Tier.Source
open Z3Source Pure.Oracle Descent
open Aperture.Pure (extend)
open Native.Ask (Check)
variable {Γ : List Ty} {i j : Nat} {a : Ty} {c : Ctx}

theorem shifted (j : Nat) (h : Γ[i]? = some a) :
    (Γ.map (rename (bump j)))[i]? = some (rename (bump j) a) := by
  rw [List.getElem?_map,h]; rfl

theorem gradePush (c : Ctx) (s : SortTy) : grade (c.push s) = grade c := by
  rw [grade,grade,Ctx.push_length]

def address (fresh : Nat) (t : SortTy) (old : SortTy → Nat → Nat)
    (u : SortTy) (i : Nat) : Nat :=
  if t = u then match i with
    | 0 => fresh
    | n+1 => old u n + 2
  else old u i + 2

def Frame.enter (t : SortTy) (h : c.allows (.set t) = true) (Δ : Frame c) :
    Frame (c.push (.set t)) where
  types := gdT t.level 0 :: stT t.level 0 :: Δ.types.map (rename (bump t.level))
  nums i := Δ.nums i + 2
  st := address 1 t Δ.st
  gd := address 0 t Δ.gd
  numeric i hi := by
    rw [deeper h, ite_eq_right (by intro k; cases k)] at hi
    exact shifted t.level (Δ.numeric i hi)
  fields u i hi := by
    rw [deeper h] at hi
    by_cases e : t = u
    · subst u
      rw [ite_eq_left rfl] at hi
      cases i with
      | zero =>
        simp only [address,ite_true]
        exact ⟨rfl,rfl⟩
      | succ i =>
        simp only [address,ite_true]
        obtain ⟨x,y⟩ := Δ.fields t i (Nat.lt_of_succ_lt_succ hi)
        have s := shifted t.level x
        have d := shifted t.level y
        rw [(natural t.level).st,bump,ite_eq_left rfl] at s
        rw [(natural t.level).gd,bump,ite_eq_left rfl] at d
        exact ⟨s,d⟩
    · have ne : t.level ≠ u.level := fun q : t.level = u.level => e ((sameLevel _ _).mp q)
      rw [ite_eq_right (fun q => e (SortTy.set.inj q.symm))] at hi
      simp only [address,e,ite_false]
      obtain ⟨x,y⟩ := Δ.fields u i hi
      have s := shifted t.level x
      have d := shifted t.level y
      rw [(natural u.level).st,bump,ite_eq_right ne] at s
      rw [(natural u.level).gd,bump,ite_eq_right ne] at d
      exact ⟨s,d⟩

variable {v : Assignment} {g : Stream} {R : PRel} {ρ : Pure.Oracle.Env} {s d : Data}
  {Δ : Frame c}

theorem enterReady {t : SortTy} (h : c.allows (.set t) = true)
    {X : Family t.level} (ok : Ready v g R Δ ρ)
    (sx : St g R t.level X s) (dx : Gd g R t.level X d) :
    Ready (v.set t.level X) g R (Frame.enter t h Δ) (extend d (extend s ρ)) := by
  constructor
  · intro i hi
    rw [deeper h,ite_eq_right (by intro k; cases k)] at hi
    exact ok.1 i hi
  · intro u i hi
    rw [deeper h] at hi
    by_cases e : t = u
    · subst u
      rw [ite_eq_left rfl] at hi
      cases i with
      | zero =>
        simp only [Assignment.set,Frame.enter,address,ite_true,dite_true,extend]
        exact ⟨sx,dx⟩
      | succ i =>
        simp only [Assignment.set,Frame.enter,address,ite_true,dite_true,extend]
        exact ok.2 t i (Nat.lt_of_succ_lt_succ hi)
    · have ne : t.level ≠ u.level := fun q : t.level = u.level => e ((sameLevel _ _).mp q)
      rw [ite_eq_right (fun q => e (SortTy.set.inj q.symm))] at hi
      simp only [Assignment.set,Frame.enter,address,dite_eq_right ne,e,ite_false,extend]
      exact ok.2 u i hi


variable {L : List Fm}
abbrev next (t : SortTy) (a : Fm) := a.lift (.set t) 0

namespace Ports
variable {T : Fm → Ty} {P Q : Fm → PRel}

def promoted (t : SortTy) (shape : ∀ a, T (next t a) = rename (bump t.level) (T a)) :
    {L : List Fm} → Ports Γ T L →
      Ports (Γ.map (rename (bump t.level))) T (L.map (next t))
  | _, .nil => .nil
  | _, .add (a := a) i h q =>
    .add i (by rw [shape]; exact shifted _ h) (promoted t shape q)

theorem still (t : SortTy) (shape : ∀ a, T (next t a) = rename (bump t.level) (T a))
    (subject : ∀ a, Q (next t a) = P a) {x : Ports Γ T L} (h : valid P ρ x) :
    valid Q ρ (x.promoted t shape) := by
  induction x with
  | nil => trivial
  | @add a as i e r ih => exact ⟨(subject a).symm ▸ h.1,ih h.2⟩
end Ports

theorem dualLift (t : SortTy) (a : Fm) :
    dual (next t a) = rename (bump t.level) (dual a) := by
  rw [next,dual,liftTy]; rfl

def above (t : SortTy) (h : c.allows (.set t) = true) (l : Ls Δ L) :
    Ls (Frame.enter t h Δ) (L.map (next t)) :=
  ((l.promoted t (liftTy t)).up (stT t.level 0)).up (gdT t.level 0)

def below (t : SortTy) (h : c.allows (.set t) = true) (l : Rs Δ L) :
    Rs (Frame.enter t h Δ) (L.map (next t)) :=
  ((l.promoted t (dualLift t)).up (stT t.level 0)).up (gdT t.level 0)

theorem aboveReady (t : SortTy) (h : c.allows (.set t) = true) (X : Family t.level)
    (s d : Data) {l : Ls Δ L} (ok : Ports.valid (pos g R v) ρ l) :
    Ports.valid (pos g R (v.set t.level X)) (extend d (extend s ρ)) (above t h l) :=
  Ports.later (Ports.later (Ports.still t _ (fun a => liftSem g R v t a X) ok) _ _) _ _

theorem belowReady (t : SortTy) (h : c.allows (.set t) = true) (X : Family t.level)
    (s d : Data) {l : Rs Δ L} (ok : Ports.valid (neg g R v) ρ l) :
    Ports.valid (neg g R (v.set t.level X)) (extend d (extend s ρ)) (below t h l) :=
  Ports.later (Ports.later (Ports.still t _
    (fun a => congrArg (fun p => Arr g p R) (liftSem g R v t a X)) ok) _ _) _ _

end Aperture.Tier.Source
