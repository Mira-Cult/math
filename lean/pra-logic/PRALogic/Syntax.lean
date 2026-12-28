import PRALogic.Signature

/-! Free-variable quantifier-free PRA syntax, scopes and substitution. -/
namespace Aperture.PRA.Object
open Bridge

def supFin : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | _+1, f => max (f 0) (supFin (fun j => f j.succ))

theorem leSup {k : Nat} (f : Fin k → Nat) (i : Fin k) : f i ≤ supFin f := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [supFin]
    exact Fin.cases (Nat.le_max_left _ _) (fun j =>
      Nat.le_trans (ih (fun j => f j.succ) j) (Nat.le_max_right _ _)) i

inductive Tm where
  | var (i : Nat)
  | op {k : Nat} (f : PR k) (v : Fin k → Tm)

inductive Fm where
  | eq (t u : Tm)
  | bot
  | imp (p q : Fm)

def Tm.zero := Tm.op (.zero : PR 0) Fin.elim0
def Tm.one (f : PR 1) (t : Tm) := Tm.op f (push t Fin.elim0)
def Tm.two (f : PR 2) (t u : Tm) := Tm.op f (push t (push u Fin.elim0))
def Tm.three (f : PR 3) (t u v : Tm) := Tm.op f (push t (push u (push v Fin.elim0)))
def Tm.succ (t : Tm) := Tm.one .succ t
def Fm.neg (p : Fm) := Fm.imp p .bot
def Fm.conj (p q : Fm) := Fm.neg (.imp p q.neg)
def Fm.disj (p q : Fm) := Fm.imp p.neg q

def Tm.bound : Tm → Nat
  | .var i => i+1
  | .op _ v => supFin fun i => (v i).bound

def Fm.bound : Fm → Nat
  | .eq t u => max t.bound u.bound
  | .bot => 0
  | .imp p q => max p.bound q.bound

def scope : List Fm → Nat
  | [] => 0
  | p::Γ => max p.bound (scope Γ)

theorem covers {p : Fm} {Γ : List Fm} (h : p ∈ Γ) : p.bound ≤ scope Γ := by
  induction Γ with
  | nil => contradiction
  | cons a Γ ih =>
    rw [scope]
    cases List.mem_cons.mp h with
    | inl e => subst p; exact Nat.le_max_left _ _
    | inr e => exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

def Tm.sub (σ : Nat → Tm) : Tm → Tm
  | .var i => σ i
  | .op f v => .op f (fun i => (v i).sub σ)

def Fm.sub (σ : Nat → Tm) : Fm → Fm
  | .eq t u => .eq (t.sub σ) (u.sub σ)
  | .bot => .bot
  | .imp p q => .imp (p.sub σ) (q.sub σ)

def extend {α : Type} (a : α) (ν : Nat → α) : Nat → α
  | 0 => a
  | i+1 => ν i

def Fm.plug (p : Fm) (t : Tm) := p.sub (extend t Tm.var)


end Aperture.PRA.Object
