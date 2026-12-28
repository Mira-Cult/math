import GradedClocks.Internal.ApertureWidth

/-! Extract the width input from normal annotations with per-kind
de Bruijn indices. This pass checks no term typing. A specialization
carries its authored normalized result and a shape witness. -/
namespace Aperture.Syntax
open Width

inductive Proper where
  | ground
  | var (i : Nat)
  | app (F : Nat) (v : Proper)
  | arr (u v : Proper)
  | all (operator : Bool) (u : Proper)

-- On crossing a binder only indices of its kind shift. At a fresh
-- specialization, use index 0 in that kind. Plain annotations need no mark.
def mark (op : Bool) (n : Option Nat) : Proper → Ty
  | .ground => .var false
  | .var i => .var (!op && n == some i)
  | .app F v => .app (op && n == some F) (mark op n v)
  | .arr u v => .arr (mark op n u) (mark op n v)
  | .all b u => .all b (mark op (if op == b then n.map Nat.succ else n) u)

def size : Proper → Nat
  | .ground => 0
  | .var _ => 0
  | .app _ u | .all _ u => size u + 1
  | .arr u v => max (size u) (size v) + 1

theorem markHeight (op : Bool) (n : Option Nat) (u : Proper) :
    height (mark op n u) = size u := by
  induction u generalizing n <;> simp_all [mark,height,size]

inductive Argument where
  | proper (u : Proper)
  | lambda (body : Proper)
  | bare (F : Nat)

def Argument.operator : Argument → Bool
  | .proper _ => false
  | _ => true

def Argument.body : Argument → Proper
  | .proper u | .lambda u => u
  | .bare F => .app F (.var 0)

def Argument.shape (a : Argument) :=
  mark false (if a.operator then some 0 else none) a.body

def plain := mark false none

structure Specialize where
  body : Proper
  arg : Argument
  result : Proper
  normalized :
    let b := mark arg.operator (some 0) body
    unmark (plain result) = unmark (if arg.operator then subst arg.shape b else plug arg.shape b)

def Specialize.row (s : Specialize) : Specialization :=
  ⟨s.arg.operator,mark s.arg.operator (some 0) s.body,s.arg.shape,plain s.result,s.normalized⟩

structure Judgment where
  context : List Proper
  result : Proper
  specialize : Option Specialize

def Judgment.row (j : Judgment) : Row :=
  ⟨j.context.map plain,plain j.result,j.specialize.map Specialize.row⟩

def maximum : List Proper → Nat
  | [] => 0
  | x::xs => max (size x) (maximum xs)

def specSize (s : Specialize) :=
  max (size s.body) (max (size s.arg.body) (size s.result))

def H : List Judgment → Nat
  | [] => 5
  | j::js => max (max (maximum (j.result::j.context))
      ((j.specialize.map specSize).getD 0)) (H js)

theorem scanPlain (xs : List Proper) : scan (xs.map (mark false none)) = maximum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,scan,ih,maximum]
    simp [markHeight]

theorem exactScan (js : List Judgment) : ceiling (js.map Judgment.row) = H js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons,ceiling,ih,H]
    obtain ⟨ctx,u,_|s⟩ := j <;>
      simp [Row.size,Judgment.row,scan,scanPlain,maximum,Specialize.row,
        Specialization.size,Argument.shape,specSize,plain,markHeight]

theorem normalizedAperture (js : List Judgment) {t : Live}
    (a : Annotation (js.map Judgment.row) t) : weight t ≤ 32 * (H js + 1) := by
  rw [← exactScan]
  exact width a

example : mark true (some 0) (.all true (.all false (.arr
    (.app 0 (.var 0)) (.app 1 (.var 0))))) =
    .all true (.all false (.arr (.app false (.var false)) (.app true (.var false)))) := rfl

#print axioms normalizedAperture
end Aperture.Syntax
