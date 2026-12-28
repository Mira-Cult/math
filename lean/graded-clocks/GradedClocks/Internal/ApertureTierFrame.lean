import GradedClocks.Internal.ApertureTierMethods

/-! Operational slots for the open antecedent and continuation ports.
The frame lists physical addresses in the current untyped environment.
Adding a proof port does not force any set method. -/
namespace Aperture.Tier.Source
open Z3Source Pure.Oracle Descent
open Aperture.Pure (extend)
open Tame (Check)

abbrev grade (c : Ctx) := c.length - 2
abbrev dual (a : Fm) := fn (ty a) N
abbrev neg (g : Stream) (R : PRel) (v : Assignment) (a : Fm) := Arr g (sem g R a v) R

theorem authorized {c : Ctx} {t : SortTy} (h : c.allows (.set t) = true) : t.level ≤ grade c := by
  have e : t.level+1 < c.length := of_decide_eq_true h
  unfold grade; omega

theorem incDepth (c : Ctx) (j i : Nat) (h : j < c.length) :
    (incAt j c).getD i 0 = if i = j then c.getD i 0 + 1 else c.getD i 0 := by
  induction c generalizing i j with
  | nil => simp at h
  | cons n c ih =>
    cases j <;> cases i
    · rfl
    · rw [ite_eq_right (by omega)]; rfl
    · rw [ite_eq_right (by omega)]; rfl
    · simp only [incAt,List.getD_eq_getElem?_getD,List.getElem?_cons_succ,Nat.succ.injEq]
      exact ih _ _ (Nat.lt_of_succ_lt_succ h)

theorem deeper {c : Ctx} {s : SortTy} (h : c.allows s = true) (t : SortTy) :
    (c.push s).depth t = if t = s then c.depth t + 1 else c.depth t := by
  simp only [Ctx.depth,Ctx.push,incDepth _ _ _ (of_decide_eq_true h),sameLevel]

structure Frame (c : Ctx) where
  types : List Ty
  nums : Nat → Nat
  st : SortTy → Nat → Nat
  gd : SortTy → Nat → Nat
  numeric : ∀ i, i < c.depth .nat → types[nums i]? = some N
  fields : ∀ t i, i < c.depth (.set t) →
    types[st t i]? = some (stT t.level i) ∧ types[gd t i]? = some (gdT t.level i)

theorem emptyDepth (n : Nat) (t : SortTy) : (Ctx.empty n).depth t = 0 := by
  simp [Ctx.empty,Ctx.depth,List.getD_eq_getElem?_getD,List.getElem?_replicate]
  split <;> rfl

def Frame.start (n : Nat) : Frame (Ctx.empty n) where
  types := []
  nums := id
  st _ := id
  gd _ := id
  numeric i h := by rw [emptyDepth] at h; contradiction
  fields t i h := by rw [emptyDepth] at h; contradiction

variable {c : Ctx} {g : Stream} {R : PRel} {v : Assignment} {ρ : Pure.Oracle.Env}
  {L K : List Fm} {a : Fm} {Δ : Frame c}

def Frame.push (a : Ty) (Δ : Frame c) : Frame c where
  types := a :: Δ.types
  nums i := Δ.nums i + 1
  st t i := Δ.st t i + 1
  gd t i := Δ.gd t i + 1
  numeric := Δ.numeric
  fields := Δ.fields

local infixr:67 " +: " => Frame.push

def Ready (v : Assignment) (g : Stream) (R : PRel) (Δ : Frame c) (ρ : Pure.Oracle.Env) :=
  (∀ i, i < c.depth .nat → ρ (Δ.nums i) = .num (v.nums i)) ∧
  (∀ t i, i < c.depth (.set t) →
    St g R t.level (v.sets t.level i) (ρ (Δ.st t i)) ∧
    Gd g R t.level (v.sets t.level i) (ρ (Δ.gd t i)))

theorem readyStart (n : Nat) : Ready v g R (Frame.start n) ρ := by
  constructor
  · intro i e; rw [emptyDepth] at e; contradiction
  · intro t i e; rw [emptyDepth] at e; contradiction

theorem pushReady (ok : Ready v g R Δ ρ) (t : Ty) (x : Data) :
    Ready v g R (t +: Δ) (extend x ρ) := ok

inductive Ports (Γ : List Ty) (T : Fm → Ty) : List Fm → Type
  | nil : Ports Γ T []
  | add {a as} (i : Nat) (h : Γ[i]? = some (T a)) (rest : Ports Γ T as) : Ports Γ T (a::as)

namespace Ports
variable {Γ : List Ty} {T : Fm → Ty} {P : Fm → PRel}

def valid (P : Fm → PRel) (ρ : Pure.Oracle.Env) : {L : List Fm} → Ports Γ T L → Prop
  | _, .nil => True
  | _, .add (a := a) i _ rest => P a (ρ i) ∧ valid P ρ rest

def top : Ports Γ T (a::L) → Nat
  | .add i _ _ => i
def tail : Ports Γ T (a::L) → Ports Γ T L
  | .add _ _ r => r
theorem typed (x : Ports Γ T (a::L)) : Γ[x.top]? = some (T a) := by
  cases x with | add _ h _ => exact h
theorem good {x : Ports Γ T (a::L)} (h : valid P ρ x) : P a (ρ x.top) := by
  cases x; exact h.1
theorem rest {x : Ports Γ T (a::L)} (h : valid P ρ x) : valid P ρ x.tail := by
  cases x; exact h.2

def up (u : Ty) : {L : List Fm} → Ports Γ T L → Ports (u::Γ) T L
  | _, .nil => .nil
  | _, .add i h rest => .add (i+1) h (up u rest)
theorem later {x : Ports Γ T L} (h : valid P ρ x) (u : Ty) (y : Data) :
    valid P (extend y ρ) (x.up u) := by
  induction x with
  | nil => trivial
  | add i h' r ih => exact ⟨h.1,ih h.2⟩

end Ports

abbrev Ls (Δ : Frame c) := Ports Δ.types ty
abbrev Rs (Δ : Frame c) := Ports Δ.types dual
abbrev pos (g : Stream) (R : PRel) (v : Assignment) (a : Fm) := sem g R a v

structure Proof (c : Ctx) (L K : List Fm) where
  term : ∀ Δ : Frame c, Ls Δ L → Rs Δ K → E
  typed : ∀ Δ l k, Check (grade c) Δ.types (term Δ l k) N
  sound : ∀ Δ l k g R v ρ, Ready v g R Δ ρ →
    Ports.valid (pos g R v) ρ l → Ports.valid (neg g R v) ρ k →
    Comp g R (.run (term Δ l k) ρ)

structure Stable (c : Ctx) (a : Fm) where
  term : Frame c → E
  typed : ∀ Δ, Check (grade c) Δ.types (term Δ) (sty (ty a))
  sound : ∀ Δ g R v ρ, Ready v g R Δ ρ →
    Comp g (Stab g R (sem g R a v)) (.run (term Δ) ρ)

end Aperture.Tier.Source
