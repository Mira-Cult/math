import GradedClocks.Internal.ApertureTierCode
import GradedClocks.Realization.ParametricMove

/-! Reindex an open body by supplying explicit maps between two roles.
The case of a neutral positive application composes the operand maps
on both sides before calling the map at its family head. -/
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

theorem shieldStep (a : Natural S i) (f : Natural F i) (le : i+5 ≤ d) (z : Nat) :
    Maps (.shift 1) false d (shield b k (later F z) (later S z))
      (shield b k (later F (z+1)) (later S (z+1))) := by
  first | (apply ParametricLive.shieldStep (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.shieldStep <;> assumption)

theorem shellReplay (a : Natural S i) (p : Natural F i) (le : i+5 ≤ d) (Y : ObjAt g d k)
    (h : Code b Γ f (shield b k (later F 1) (later S 1))) :
    Code b Γ (.replay f) (shell b k (later S 1) Y (F 0 Y)) := by
  simp only [codeEq] at *
  first | (apply ParametricLive.shellReplay (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.shellReplay <;> assumption)

theorem cneutral {t : P}
    (a : Natural S i) (c : Natural T i) (p : Natural F i) (q : Natural K i)
    (le : i+6 ≤ d) (h : Flow σ) (l : Sends b σ x S T)
    (r : Sends b σ y T S) (u : Sends b σ t F K) :
    Code b (σ 0) (neutral k x y t)
      (Arr b (shield b k F S) (shield b k K T)) := by
  simp only [codeEq,sendsEq] at *
  first | (apply ParametricLive.cneutral (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.cneutral <;> assumption)

theorem nowArr {p q : DuoP} (a : Ready A i) (c : Ready B i)
    (e : Ready C i) (w : Ready D i) (le : i+2 ≤ d)
    (l : Now b Γ p A B) (r : Now b Γ q C D) :
    Now b Γ (fun t => Tier.Factor.arrMap (p (!t)) (q t)) (Arr b A C) (Arr b B D) := by
  simp only [nowEq] at *
  first | (apply ParametricLive.nowArr (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.nowArr <;> assumption)

theorem nowAll (a : Valid R G) (e : Valid R H) (x : ht u + R ≤ i) (y : ht v + R ≤ i)
    (le : i+2 ≤ d) (h : Flow σ)
    (r : ∀ Y, Now b (σ 1) p (interp b u (plus G k Y)) (interp b v (plus H k Y))) :
    Now b (σ 0) (fun t => Tier.Factor.allMap k (p t)) (interp b (.all k u) G)
      (interp b (.all k v) H) := by
  simp only [nowEq] at *
  first | (apply ParametricLive.nowAll (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.nowAll <;> assumption)

def PairAt (b : Body g d) (σ : Pool g d) (j c : Nat) (p : DuoP) (G H : Store g d) :=
  G.root = H.root ∧ ∀ k i, Pair b σ (atHead j c k i p) (G.atV k i) (H.atV k i)

theorem pairAtEq (b : Body g d) (σ : Pool g d) (j c : Nat) (p : DuoP) (G H : Store g d) :
    PairAt b σ j c p G H = ParametricLive.PairAt (ParametricRealize.rawModeRuntime b) σ j c p G H := by
  unfold PairAt ParametricLive.PairAt
  simp only [pairEq]

theorem PairAt.rise (r : PairAt b σ j c p G H) (z : Nat) :
    PairAt b (after σ z) j c p (Live.rise G z) (Live.rise H z) := by
  simp only [pairAtEq] at *
  first | (apply ParametricLive.PairAt.rise (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.PairAt.rise <;> assumption)

theorem PairAt.fresh (s : Flow σ) (h : Valid R G) (le : R+2 ≤ d) (e : Pair b σ p S T) :
    PairAt b σ k 0 p (bind G k S) (bind G k T) := by
  simp only [pairEq,pairAtEq] at *
  first | (apply ParametricLive.PairAt.fresh (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.PairAt.fresh <;> assumption)

theorem PairAt.plus (r : PairAt b σ j c p G H) (s : Flow σ) (le : 2 ≤ d)
    (k : Nat) (Y : ObjAt g d k) :
    PairAt b (after σ 1) j (raised j c k) p (Live.plus G k Y) (Live.plus H k Y) := by
  simp only [pairAtEq] at *
  first | (apply ParametricLive.PairAt.plus (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.PairAt.plus <;> assumption)

theorem transport (s : Flow σ) (a : Valid R G) (e : Valid R H)
    (h : PairAt b σ j c p G H) (u : Ty) (le : ht u+R+6 ≤ d) :
    Now b (σ 0) (move j p c u) (interp b u G) (interp b u H) := by
  simp only [nowEq,pairAtEq] at *
  first | (apply ParametricLive.transport (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.transport <;> assumption)

end Aperture.Graded.Live
