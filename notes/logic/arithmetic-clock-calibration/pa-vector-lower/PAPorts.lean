import PAOrdinary
/-! A small schema language for arithmetic templates. Inputs are wired
through three temporary variables ≥64; an unbounded opaque arithmetic
formula can occupy a port without being traversed by the proof generator.
This is merely notation: elaboration returns the original Hilbert Cert. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary.Fib

inductive Pin where | axis | before | cone | coeff
  deriving DecidableEq, Repr

structure Ports where
  rel : Pin → PA.Form
  ordinary : Bool
  fresh : ∀ n, n < 64 → ∀ j, n ∉ (rel j).freeVars
  clean : ∀ n t, (∀ i ∈ t.vars, i < 64) → ∀ j, PA.SafeSubst n t (rel j)

def Port (t u v : Term) (p : PA.Form) : PA.Form :=
  .ex 64 (.ex 65 (.ex 66
    (.and (.eq (.var 64) t) (.and (.eq (.var 65) u) (.and (.eq (.var 66) v) p)))))

def base (A : Ports) (j : Pin) (t u v : Term) : PA.Form :=
  if j == .axis && A.ordinary then .lt t u else Port t u v (A.rel j)

inductive F
  | pin (j : Pin) (t u v : Term)
  | probe (t : Term)
  | eq (t u : Term)
  | lt (t u : Term)
  | arr (p q : F)
  | no (p : F)
  | all (x : Nat) (p : F)
  deriving DecidableEq, Repr

namespace F
def yes (p q : F) := no (arr p (no q))
def either (p q : F) := arr (no p) q
def some (x : Nat) (p : F) := no (all x (no p))
def read (A : Ports) : F → Form
 | .pin j t u v => lift (base A j t u v)
 | .probe t => .probe t
 | .eq t u => .eq t u
 | .lt t u => .lt t u
 | .arr p q => .imp (p.read A) (q.read A)
 | .no p => .neg (p.read A)
 | .all i p => .all i (p.read A)

def uses (x : Nat) : F → Bool
 | .pin _ t u v => t.vars.contains x || u.vars.contains x || v.vars.contains x
 | .probe t => t.vars.contains x
 | .eq t u | .lt t u => t.vars.contains x || u.vars.contains x
 | .arr p q => uses x p || uses x q
 | .no p => uses x p
 | .all i p => i != x && uses x p

def room (x : Nat) (t : Term) : F → Bool
 | .arr p q => room x t p && room x t q
 | .no p => room x t p
 | .all i p => i == x || (!t.vars.contains i && room x t p)
 | _ => true

def plug (x : Nat) (t : Term) : F → F
 | .pin j r u v => .pin j (r.subst x t) (u.subst x t) (v.subst x t)
 | .probe r => .probe (r.subst x t)
 | .eq r u => .eq (r.subst x t) (u.subst x t)
 | .lt r u => .lt (r.subst x t) (u.subst x t)
 | .arr p q => .arr (plug x t p) (plug x t q)
 | .no p => .no (plug x t p)
 | .all i p => if i=x then .all i p else .all i (plug x t p)

def low (t : Term) := t.vars.all (· < 64)

variable (A : Ports) (x : Nat) (hx : x < 64)
include hx
theorem ignore (p : F) (h : uses x p = false) : x ∉ (p.read A).freeVars := by
  induction p with
  | pin j r u v =>
    have b := A.fresh x hx j
    simp [uses] at h
    simp only [read,lift_free,base]; split
    · simp [PA.Form.freeVars,h]
    · simp [Port,PA.Form.ex,PA.Form.and,PA.Form.freeVars,Term.vars,h,b]
  | probe | eq | lt => simp [uses] at h; simp [read,Form.freeVars,h]
  | arr p q i k => simp [uses] at h; simp [read,Form.freeVars,i h.1,k h.2]
  | no p ih => exact ih h
  | all y p ih =>
    by_cases b : y=x
    · simp [read,Form.freeVars,b]
    · simp [uses,b] at h; simp [read,Form.freeVars,ih h]

omit hx in
theorem cleared (t : Term) (ht : low t) (p : F) (h : room x t p) :
    SafeSubst x t (p.read A) := by
  have lt : ∀ i ∈ t.vars, i < 64 := by simpa [low] using ht
  induction p with
  | pin j r u v =>
    simp only [read,lift_safe,base]; split
    · trivial
    · have ny : ∀ i, 64 ≤ i → i ∉ t.vars := fun i l u => Nat.not_lt_of_ge l (lt i u)
      simp [Port,PA.Form.ex,PA.Form.and,PA.SafeSubst,ny 64 (by decide),
        ny 65 (by decide),ny 66 (by decide),A.clean x t lt j]
  | arr p q a b => simp [room] at h; exact ⟨a h.1,b h.2⟩
  | no p ih => exact ih h
  | all y p ih =>
    simp [room] at h
    exact h.imp_right (fun e => ⟨e.1,ih e.2⟩)
  | _ => trivial

theorem put (t : Term) (p : F) : (p.plug x t).read A = (p.read A).subst x t := by
  induction p with
  | pin j r u v =>
    have auxTerm (r : Term) (b : x ∉ r.vars) : r.subst x t = r := by
      induction r with
      | var i => simp [Term.vars] at b; simp [Term.subst, Ne.symm b]
      | zero => rfl
      | succ r ih => exact congrArg Term.succ (ih b)
      | add r s i k | mul r s i k =>
        simp [Term.vars] at b; simp [Term.subst,i b.1,k b.2]
    have aux (a : PA.Form) (h : x ∉ a.freeVars) : a.subst x t = a := by
      induction a with
      | eq r s | lt r s =>
        simp [PA.Form.freeVars] at h; simp [PA.Form.subst,auxTerm r h.1,auxTerm s h.2]
      | imp a b i k => simp [PA.Form.freeVars] at h; simp [PA.Form.subst,i h.1,k h.2]
      | neg a i => exact congrArg PA.Form.neg (i h)
      | all y a i =>
        by_cases e : y=x
        · simp [PA.Form.subst,e]
        · simp [PA.Form.freeVars,Ne.symm e] at h
          simp [PA.Form.subst,e,i h]
    have n : 64 ≠ x := by omega
    have m : 65 ≠ x := by omega
    have l : 66 ≠ x := by omega
    simp only [read,plug,←lift_subst,base]
    split
    · rfl
    simp [Port,PA.Form.ex,PA.Form.and,PA.Form.subst,Term.subst,n,m,l,aux _ (A.fresh x hx j)]
  | all i p ih => by_cases e : i=x <;> simp [plug,read,Form.subst,e,ih]
  | arr p q i k => simp [plug,read,Form.subst,i,k]
  | no p i => exact congrArg Form.neg i
  | _ => rfl
end F
end PALogic.Spec.PA.Unary.Fib
