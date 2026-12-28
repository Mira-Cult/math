import GradedClocks.Internal.ApertureTier
import GradedClocks.Internal.ApertureFork

/-! The erased terms and Sees judgment are those of ApertureFork.
Induction on the new typing rules gives existence of the observation. -/
namespace Aperture.Tier
open Aperture.Pure

def N := Ty.all 0 (.arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0)))

inductive Deriv : List Ty → T → Ty → Type where
  | var {Γ : List Ty} {i a} : Γ[i]? = some a → Deriv Γ (.var i) a
  | lam {Γ b a u} : Deriv (a::Γ) b u → Deriv Γ (.lam b) (.arr a u)
  | app {Γ f x a b} : Deriv Γ f (.arr a b) → Deriv Γ x a → Deriv Γ (.app f x) b
  | z {Γ} : Deriv Γ .z .ground
  | q {Γ k} : Deriv Γ k (.arr N .ground) → Deriv Γ (.q k) .ground
  | gen {Γ : List Ty} {j t a} : Deriv (Γ.map (rename (bump j))) t a → Deriv Γ t (.all j a)
  | spec {Γ t j a} (x : Ty) : Deriv Γ t (.all j a) → Deriv Γ t (inst j 0 x a)

structure Candidate where
  holds : T → Prop
  expand : ∀ {u v}, Head u v → holds v → holds u

instance : CoeFun Candidate (fun _ => T → Prop) := ⟨Candidate.holds⟩

def observed : Candidate :=
  ⟨fun m => ∃ t, Sees m t, by
    rintro u v h ⟨t,g⟩
    exact ⟨t,.beta h g⟩⟩

def arrow (A B : Candidate) : Candidate where
  holds f := ∀ x, A x → B (.app f x)
  expand e g x a := B.expand (.left e) (g x a)

def forallR {α : Type} (F : α → Candidate) : Candidate where
  holds x := ∀ i, F i x
  expand e g i := (F i).expand e (g i)

def observeAlg : Alg Candidate where
  base := observed
  arrow := arrow
  forallR _ := forallR
  ap _ F y := F y

theorem strict : Strict observeAlg := by intro _ _ _; rfl

theorem contract (ρ : Pure.Env) (b x : T) :
    Head (.app (sub ρ (.lam b)) x) (sub (extend x ρ) b) := by
  have e : extend x ρ = sub (extend x T.var) ∘ Pure.up ρ := by
    funext i; cases i with
    | zero => rfl
    | succ i => exact (dropShift x (ρ i)).symm
  rw [e,← subComp]
  exact .beta

theorem numeral (α : Dict Candidate) (n : Nat) : sem observeAlg N α (church n) := by
  intro Y f hf x hx
  change Candidate at Y
  apply Y.expand (.left .beta)
  unfold plug
  rw [sub,subPower]
  change Y (.app (.lam (power (shift f) (.var 0) n)) x)
  apply Y.expand .beta
  unfold plug
  rw [subPower]
  change Y (power (plug (shift f) x) x n)
  rw [dropShift]
  induction n with
  | zero => exact hx
  | succ n ih => exact hf _ ih

abbrev Types := Dict Candidate

def Related (α : Types) (Γ : List Ty) (ρ : Pure.Env) :=
  ∀ {i : Nat} {a}, Γ[i]? = some a → sem observeAlg a α (ρ i)

variable {α : Types} {Γ : List Ty} {ρ : Pure.Env} {m : T} {a : Ty}

theorem Related.add {x} (h : Related α Γ ρ) (e : sem observeAlg a α x) :
    Related α (a::Γ) (extend x ρ) := by
  intro i b g
  cases i with
  | zero =>
    have eq : a = b := Option.some.inj g
    subst b; exact e
  | succ i => exact h (i := i) g

theorem Related.weak (h : Related α Γ ρ) (k : Nat) (Y : Obj Candidate k) :
    Related (push α k Y) (Γ.map (rename (bump k))) ρ := by
  intro i b g
  rw [List.getElem?_map] at g
  cases e : Γ[i]? with
  | none => simp [e] at g
  | some u =>
    rw [e] at g
    have eq : rename (bump k) u = b := Option.some.inj g
    rw [← eq,viaSem observeAlg (Via.bumped α k Y)]
    exact h e

theorem fundamental (d : Deriv Γ m a) (h : Related α Γ ρ) :
    sem observeAlg a α (sub ρ m) := by
  induction d generalizing α ρ with
  | var e => exact h e
  | @lam Γ b u v d ih =>
    intro x e
    apply (sem observeAlg v α).expand (contract ρ b x)
    exact ih (h.add e)
  | app f a i j => exact i h _ (j h)
  | z => exact ⟨_,Sees.stop⟩
  | @q Γ k d ih =>
    have obs (n : Nat) : ∃ t, Sees (.app (sub ρ k) (church n)) t := ih h _ (numeral α n)
    exact ⟨_,.ask (fun n => Classical.choose_spec (obs n))⟩
  | @gen _ j _ _ _ ih =>
    intro Y; exact ih (h.weak j Y)
  | spec x _ ih =>
    rw [semInst strict]; exact ih h _

def defaults : (k : Nat) → Nat → Obj Candidate k
  | 0 => fun _ => observed
  | _+1 => fun _ _ => observed

theorem witness (d : Deriv [] m .ground) : ∃ t, Sees m t := by
  have h := fundamental d (α := defaults) (ρ := T.var) (by intro i a e; simp at e)
  rw [subId] at h
  exact h

theorem unique (d : Deriv [] m .ground) :
    ∃ t, Sees m t ∧ ∀ s, Sees m s ↔ s = t := by
  obtain ⟨t,h⟩ := witness d
  exact ⟨t,h,fun s => ⟨fun hs => hs.unique h,fun g => g.symm ▸ h⟩⟩

end Aperture.Tier

namespace Aperture.Tier.Capture4
open Aperture.Pure
def same (u : Ty) := Ty.arr u u
def rest (u : Ty) := Ty.all 0 (.all 1 (same u))
def idm := T.lam (.var 0)
def I (u : Ty) : Deriv [] idm (same u) := .lam (.var rfl)
def head := Ty.app 1 0 v

def gPart : Deriv [] idm (rest (same older)) :=
  Deriv.spec a (Deriv.gen (j := 2) (Γ := []) (Deriv.gen (j := 0) (Γ := [])
    (Deriv.gen (j := 1) (Γ := []) (I head))))
def fPart : Deriv [] idm (rest (same (.var 1))) :=
  Deriv.spec (.var 0) (Deriv.gen (j := 1) (Γ := []) gPart)
def xPart : Deriv [] idm (rest (same .ground)) :=
  Deriv.spec .ground (Deriv.gen (j := 0) (Γ := []) fPart)
def yPart : Deriv [] idm (.all 1 (same (same .ground))) := Deriv.spec N xPart
def wPart : Deriv [] idm (same (same .ground)) := Deriv.spec .ground yPart

def prepend := T.lam (.q (.lam (.var 1)))
def term := T.app (.app idm prepend) .z
def typing : Deriv [] term .ground :=
  .app (.app wPart (.lam (.q (.lam (.var rfl))))) .z
def asked := Tree.node (fun _ : Nat => .leaf)
theorem sees : Sees term asked := by
  apply Sees.beta (.left .beta)
  apply Sees.beta .beta
  apply Sees.ask
  intro n
  exact .beta .beta .stop

theorem control : ∀ t, Sees term t ↔ t = asked := by
  obtain ⟨_,_,hs⟩ := unique typing
  exact fun t => (hs t).trans (by rw [(hs asked).mp sees])

end Aperture.Tier.Capture4
