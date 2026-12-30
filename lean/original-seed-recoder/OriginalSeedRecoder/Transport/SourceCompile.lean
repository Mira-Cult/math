import OriginalSeedRecoder.Transport.SourcePlan

/-! Model proof by failing-child selection. Only the requested instance
    of each child's sequent is proved. In particular, a nonstandard proof
    is never traversed by an external well-foundedness principle. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

open Graded.PrimitiveDescent
open Checker (infer childCtx nextCtx)

variable {φ : Nat → Slice} {c p : M}

theorem compileBy (h : ∀ t : Nat, 1 ≤ t → t ≤ 29 → Step M t (φ t))
    (ok : Checker.Good c p) (z : M) : Job c p z (compiled φ c p z) := by
  refine Checker.byProof (fun c p x => Job c p x (compiled φ c p x)) (postedTest φ)
    (dispatch (fun t => (φ t).fst)) (dispatch (fun t => (φ t).snd))
    (dispatchTerm _) (dispatchTerm _) ?_ c p z ok
  intro t k a l r x lo hi g u w
  obtain ⟨v,d,e,D,b,n,i,j,rfl⟩ := unpackRequest x
  rw [dispatched _ hi] at u w
  let y := requestN v d e D b n i j
  let h0 := premise t k a l r y
  let lhs := compiled φ (childCtx t k a) l (at1 (φ t).fst h0)
  let rhs := compiled φ k r (at1 (φ t).snd h0)
  have leaf (no : t < 3 ∨ 24 ≤ t) :
      compiled φ k (nodeN (lit t) a l r) y =
      at1 (φ t).glue (pairN h0 (pairN Z Z)) :=
    visitLeaf _ _ _ _ _ no hi
  have one (ar : 3 ≤ t ∧ t < 24) (notb : ¬Walk.Binary t) :
      compiled φ k (nodeN (lit t) a l r) y =
      at1 (φ t).glue (pairN h0 (pairN lhs Z)) := by
    unfold compiled
    rw [visitUnary _ _ _ _ _ ar notb]
    change at1 (φ t).glue (pairN h0 (pairN (visit (programKit φ) l
      (at1 ((programKit φ).first t) (premise t k a l r y))) Z)) = _
    rw [fstJob];rfl
  have two (ar : 3 ≤ t ∧ t < 24) (b2 : Walk.Binary t) :
      compiled φ k (nodeN (lit t) a l r) y =
      at1 (φ t).glue (pairN h0 (pairN lhs rhs)) := by
    unfold compiled
    rw [visitBinary _ _ _ _ _ ar b2]
    change at1 (φ t).glue (pairN h0 (pairN (visit (programKit φ) l
      (at1 ((programKit φ).first t) (premise t k a l r y))) (visit (programKit φ) r
      (at1 ((programKit φ).second t) (premise t k a l r y))))) = _
    rw [fstJob,sndJob];rfl
  change Job k (nodeN (lit t) a l r) y (compiled φ k (nodeN (lit t) a l r) y)
  by_cases ar : 3 ≤ t ∧ t < 24
  · by_cases b2 : Walk.Binary t
    · rw [two ar b2]
      exact (jobEq ..).mpr (h t lo hi k a l r v d e D b n i j lhs rhs g u w)
    · rw [one ar b2]
      exact (jobEq ..).mpr (h t lo hi k a l r v d e D b n i j lhs Z g u (fun m => (b2 m).elim))
  · rw [leaf (by omega)]
    have e0 : ¬ Walk.Binary t := by unfold Walk.Binary;omega
    exact (jobEq ..).mpr (h t lo hi k a l r v d e D b n i j Z Z g
      (fun m => (ar m).elim) (fun m => (e0 m).elim))

#print axioms compileBy
end Aperture.PRA.Finite.Expr.Plain
