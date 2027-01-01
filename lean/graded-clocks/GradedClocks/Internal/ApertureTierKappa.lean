import GradedClocks.Internal.ApertureTierMove
import GradedClocks.Realization.ParametricKappa

/-! At an active family head, open the actual operand and use the
lower-grade adapter. The reverse direction opens at a fresh pivot,
then transports through the old body with a pair of composed maps.
No generated adapter code is passed to a recursive request. -/
namespace Aperture.Graded.Live
open Aperture.Graded.Raw
open Aperture.Graded.Realize (Demand At Arr All Closed Wraps Maps Cast Saved Payload Slot
  Builds variableOK lamOK feedOK genOK replayOK stable allWrap)
open Aperture.Tier (Ty Obj Rename lift under bump rename lower raised localCut operand argOperand inst)
open Aperture.Tier.Factor (Cut)
open Aperture.Tier.Scan (ht)

variable {g d i R j k c z : Nat} {b : Body g d} {m n : Link} {a u v : Ty}
  {A B C D : Demand g d} {G H L : Store g d} {S T U : View g d k}
open Aperture.Pure (extend)
open Aperture.Tier.Factor (P erase run beta)
variable {f x y : P} {Γ Δ : List (Demand g d)} {ρ : Pure.Env}
  {l : List (Value g d)} {r : Nat → Nat} {o : Nat}
open Aperture.Tier.Factor (ident point comp neutral lift3 atHead move)
variable {σ : Pool g d} {p q : DuoP} {F K : View g d (k+1)}
open Aperture.Tier.Factor (active act forward reverse change)
open Aperture.Tier.Scan (Req)
open Aperture.Tier (splice)

@[simp] theorem arg0 (b : Body g d) (a : Ty) (G : Store g d) :
    arg b 0 a G 0 () = interp b a G := by
  first | (apply ParametricLive.arg0 (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.arg0 <;> assumption)

@[simp] theorem argS (b : Body g d) (a : Ty) (G : Store g d)
    (k : Nat) (Y : ObjAt g d k) :
    arg b (k+1) a G 0 Y = interp b a (plus G k Y) := by
  first | (apply ParametricLive.argS (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.argS <;> assumption)

theorem forwardOK (s : Valid R G) (h : Natural S R) (q : Natural T R)
    (x : Ready B R) (le : ht a+R+6 ≤ d) (child : Pair b σ p S T)
    (lower : Code b (σ 0) f (Arr b (interp b a (bind G k T)) B)) :
    Code b (σ 0) (forward k a p f)
      (Arr b (shield b k (arg b (k+1) a G) S) B) := by
  simp only [codeEq,pairEq] at *
  first | (apply ParametricLive.forwardOK (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.forwardOK <;> assumption)

theorem reverseOK (flow : Flow σ) (s : Valid R G) (h : Natural S R) (q : Natural T R)
    (le : ht a+R+6 ≤ d) (lv : ht v+R+6 ≤ d)
    (child : Pair b σ p S T)
    (lower : Code b (σ 1) f (Arr b (interp b v (rise G 1))
      (interp b a (bind (rise G 1) k (later T 1))))) :
    Code b (σ 0) (reverse k a p f)
      (Arr b (interp b v G) (shield b k (arg b (k+1) a G) S)) := by
  simp only [codeEq,pairEq] at *
  first | (apply ParametricLive.reverseOK (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.reverseOK <;> assumption)

open Aperture.Tier.Factor (kappa)

/-- Only the normalized, strictly lower-grade request is passed down. -/
def Down (b : Body g d) (R j : Nat) :=
  ∀ k, j = k+1 → ∀ a v G (σ : Pool g d), Req R k 0 v a → Valid 0 G → Flow σ →
    Now b (σ 0) (kappa k v a) (interp b a (bind G k (arg b k v G))) (interp b (inst k 0 v a) G)

theorem downEq (b : Body g d) (R j : Nat) :
    Down b R j = ParametricLive.Down (ParametricRealize.rawModeRuntime b) R j := by
  unfold Down ParametricLive.Down
  simp only [nowEq]
  rfl

theorem activeOK (low : Down b R (k+1)) (s : Valid 0 G) (flow : Flow σ)
    (req : Req R k 0 v a) (h : Natural S (2*R)) (le : 3*R+6 ≤ d)
    (child : Pair b σ p S (arg b k v G)) :
    Now b (σ 0) (act k a p (kappa k v a))
      (shield b k (arg b (k+1) a G) S) (interp b (inst k 0 v a) G) := by
  simp only [pairEq,nowEq,downEq] at *
  first | (apply ParametricLive.activeOK (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.activeOK <;> assumption)

def plug : Nat → Ty → Ty → Ty := ParametricLive.plug

def below : Nat → Ty → Ty → DuoP := ParametricLive.below

def recur (j : Nat) := Tier.Factor.adapt j (below j) (plug j)

theorem instEq (j : Nat) : inst j = splice j (plug j) := by
  first | (apply ParametricLive.instEq (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.instEq <;> assumption)

theorem kapEq (j : Nat) : kappa j = recur j 0 := by
  first | (apply ParametricLive.kapEq (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.kapEq <;> assumption)

theorem instVar {i : Nat} :
    inst j c a (.var i) = if j = 0 then
      if c = i then a else .var (lower c i) else .var i := by
  first | (apply ParametricLive.instVar (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.instVar <;> assumption)

theorem instArr :
    inst j c a (.arr u v) = .arr (inst j c a u) (inst j c a v) := by
  first | (apply ParametricLive.instArr (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.instArr <;> assumption)

theorem instAll :
    inst j c a (.all k u) = .all k (inst j (raised j c k) (operand j k a) u) := by
  first | (apply ParametricLive.instAll (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.instAll <;> assumption)

theorem instApp {i : Nat} : inst j c a (.app k i u) =
    let v := inst j (localCut j c k) (argOperand j a k) u
    if j = k+1 then
      if c = i then plug j a v else .app k (lower c i) v
    else .app k i v := ParametricLive.instApp

theorem recurApp {i : Nat} : recur j c a (.app k i u) =
    let p := fun t => point k (recur j (localCut j c k) (argOperand j a k) u t)
    let v := inst j (localCut j c k) (argOperand j a k) u
    if j = k+1 ∧ c = i then act k a p (below j v a)
    else fun t => neutral k (p t) (p (!t)) (ident (k+1)) := ParametricLive.recurApp

theorem Placed.shift (h : Placed G H j c (arg b j a H)) (z : Nat) :
    Placed (rise G z) (rise H z) j c (arg b j a (rise H z)) := by
  first | (apply ParametricLive.Placed.shift (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.Placed.shift <;> assumption)

theorem adaptOK (low : Down b R j) (le : 3*R+6 ≤ d) (flow : Flow σ)
    (l : Valid R G) (r : Valid 0 H) (place : Placed G H j c (arg b j a H))
    (req : Req R j c a u) :
    Now b (σ 0) (recur j c a u) (interp b u G) (interp b (inst j c a u) H) := by
  simp only [nowEq,downEq] at *
  first | (apply ParametricLive.adaptOK (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.adaptOK <;> assumption)

theorem hereditary (le : 3*R+6 ≤ d) (flow : Flow σ)
    (h : Valid 0 G) (req : Req R j 0 a u) :
    Now b (σ 0) (kappa j a u) (interp b u (bind G j (arg b j a G)))
      (interp b (inst j 0 a u) G) := by
  simp only [nowEq] at *
  first | (apply ParametricLive.hereditary (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.hereditary <;> assumption)

end Aperture.Graded.Live
