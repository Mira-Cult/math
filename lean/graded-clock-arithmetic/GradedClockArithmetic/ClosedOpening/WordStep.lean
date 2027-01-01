import GradedClockArithmetic.ClosedOpening.Iteration
import GradedClockArithmetic.ClosedOpening.Unpair

/-!
# One step of the actual extension-first word comparator

Search terms · Kleene–Brouwer order | common prefix | first disagreement |
terminal empty word | stationary iteration | object PR graphs

Arguments are arbitrary terms of the arithmetic language. For a nonempty
word succ y, the head and tail premises are the first and second graphs
on y itself. One equal head consumes one unit of the original iteration
count. No identification of that remaining count with the tail code is
assumed.
-/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.WordStep
open Aperture.Bridge Aperture.Code
open L2Logic L2Logic.ACA0.Context L2Logic.ACA0.PRWellFoundedness LogicCommon.Hilbert
open PALogic.Spec.PA (Term)
open ProgramLaws

variable {T : L2.Form → Prop} {Γ : List L2.Form}
variable {s t y x a b u v : Term}


def paired (y x s : Term) : L2.Form :=
  graph (pair (.proj 0) (.proj 1)) (pairTerms y x) s

private theorem more {p : L2.Form} {Δ : List L2.Form} (h : D T Γ p) :
    D T (Γ ++ Δ) p := weaken h (fun _ e => List.mem_append_left _ e)

private abbrev leftCode : PR 1 := one first (.proj 0)
private abbrev rightCode : PR 1 := one second (.proj 0)
private abbrev suffix : PR 1 := pair (tl leftCode) (tl rightCode)
private abbrev unequalTest : PR 1 := ltIf (hd leftCode) (hd rightCode) (inc .zero) .zero
private abbrev strip : PR 1 := eqIf (hd leftCode) (hd rightCode) suffix (.proj 0)

private theorem left (h : D T Γ (graph first (unaryTerms s) y)) :
    D T Γ (graph leftCode (unaryTerms s) y) := oneGraph (eqRefl s) h

private theorem right (h : D T Γ (graph second (unaryTerms s) x)) :
    D T Γ (graph rightCode (unaryTerms s) x) := oneGraph (eqRefl s) h

private theorem head {p : PR 1} (h : D T Γ (graph p (unaryTerms s) (.succ y)))
    (e : D T Γ (graph first (unaryTerms y) a)) :
    D T Γ (graph (hd p) (unaryTerms s) a) :=
  oneGraph (oneGraph h (predGraphSucc y)) e

private theorem tail {p : PR 1} (h : D T Γ (graph p (unaryTerms s) (.succ y)))
    (e : D T Γ (graph second (unaryTerms y) u)) :
    D T Γ (graph (tl p) (unaryTerms s) u) :=
  oneGraph (oneGraph h (predGraphSucc y)) e

theorem skipEmptyLeft (hy : D T Γ (graph first (unaryTerms s) .zero)) :
    D T Γ (graph skip (unaryTerms s) s) :=
  mp ((under T Γ).iff_mpr
    (chooseZeroBranch (.proj 0) (chooseZero rightCode (.proj 0) strip) s (left hy)))
    (eqRefl _)

theorem finalEmptyLeft (hy : D T Γ (graph first (unaryTerms s) .zero)) :
    D T Γ (graph finalTest (unaryTerms s) .zero) :=
  mp ((under T Γ).iff_mpr
    (chooseZeroBranch .zero (chooseZero rightCode (inc .zero) unequalTest) .zero (left hy)))
    (eqRefl _)

theorem skipEmptyRight (hy : D T Γ (graph first (unaryTerms s) (.succ y)))
    (hx : D T Γ (graph second (unaryTerms s) .zero)) :
    D T Γ (graph skip (unaryTerms s) s) := by
  let H := under T Γ
  exact H.mp (H.iff_mpr (iffTrans
      (chooseSuccBranch (.proj 0) (chooseZero rightCode (.proj 0) strip) s (left hy))
      (chooseZeroBranch (.proj 0) strip s (right hx)))) (eqRefl _)

theorem finalEmptyRight (hy : D T Γ (graph first (unaryTerms s) (.succ y)))
    (hx : D T Γ (graph second (unaryTerms s) .zero)) :
    D T Γ (graph finalTest (unaryTerms s) (.num 1)) := by
  let H := under T Γ
  have one : D T Γ (graph (inc .zero) (unaryTerms s) (.num 1)) :=
    incValue (x:=.zero) (a:=.zero) (eqRefl _)
  exact H.mp (H.iff_mpr (iffTrans
      (chooseSuccBranch .zero (chooseZero rightCode (inc .zero) unequalTest) (.num 1) (left hy))
      (chooseZeroBranch (inc .zero) unequalTest (.num 1) (right hx)))) one

section Nonempty
variable (hy : D T Γ (graph first (unaryTerms s) (.succ y)))
    (hx : D T Γ (graph second (unaryTerms s) (.succ x)))
    (ha : D T Γ (graph first (unaryTerms y) a))
    (hb : D T Γ (graph first (unaryTerms x) b))
include hy hx

private theorem skipBoth (out : Term) :
    D T Γ (.iff (graph skip (unaryTerms s) out) (graph strip (unaryTerms s) out)) :=
  iffTrans (chooseSuccBranch (.proj 0) (chooseZero rightCode (.proj 0) strip) out (left hy))
    (chooseSuccBranch (.proj 0) strip out (right hx))

private theorem finalBoth (out : Term) :
    D T Γ (.iff (graph finalTest (unaryTerms s) out) (graph unequalTest (unaryTerms s) out)) :=
  iffTrans (chooseSuccBranch .zero (chooseZero rightCode (inc .zero) unequalTest) out (left hy))
    (chooseSuccBranch (inc .zero) unequalTest out (right hx))

include ha hb

theorem skipDifferent (ne : D T Γ (.neg (.eq a b))) :
    D T Γ (graph skip (unaryTerms s) s) := by
  let H := under T Γ
  have e := iffTrans (skipBoth hy hx s)
    (eqIfLaw suffix (.proj 0) s (head (left hy) ha) (head (right hx) hb))
  exact H.mp (H.iff_mpr e) (H.or_inr (H.and_intro ne (eqRefl s)))

theorem skipEqual (eq : D T Γ (.eq a b))
    (hu : D T Γ (graph second (unaryTerms y) u))
    (hv : D T Γ (graph second (unaryTerms x) v))
    (ht : D T Γ (paired u v t)) :
    D T Γ (graph skip (unaryTerms s) t) := by
  let H := under T Γ
  have tails := Iteration.pairRead t (tail (left hy) hu) (tail (right hx) hv)
  have e := iffTrans (skipBoth hy hx t)
    (eqIfLaw suffix (.proj 0) t (head (left hy) ha) (head (right hx) hb))
  exact H.mp (H.iff_mpr e) (H.or_inl (H.and_intro eq (H.mp (H.iff_mpr tails) ht)))

theorem finalHeads :
    D T Γ (.iff (graph finalTest (unaryTerms s) (.num 1)) (.lt a b)) :=
  iffTrans (finalBoth hy hx (.num 1)) (ltLaw (head (left hy) ha) (head (right hx) hb))

theorem finalNotLess (hn : D T Γ (.neg (.lt a b))) :
    D T Γ (graph finalTest (unaryTerms s) .zero) := by
  let H := under T Γ
  have e := iffTrans (finalBoth hy hx .zero)
    (ltIfLaw (inc .zero) .zero .zero (head (left hy) ha) (head (right hx) hb))
  exact H.mp (H.iff_mpr e) (H.or_inr (H.and_intro hn (eqRefl .zero)))

end Nonempty

/-- Run the comparator at an explicit remaining count on the paired state. -/
def run : PR 2 := one finalTest (iterate skip)

private theorem reverseIff {p q : L2.Form} (h : D T Γ (.iff p q)) : D T Γ (.iff q p) :=
  iffIntro ((under T Γ).iff_mpr h) ((under T Γ).iff_mp h)

theorem compareRun (out : Term) (hs : D T Γ (paired y x s)) :
    D T Γ (.iff (graph compareWords (pairTerms y x) out)
      (graph run (pairTerms y s) out)) := by
  apply withGraphValue (iterate skip) (pairTerms y s) _ []
  intro z _ hz
  have c : D T Γ (graph (.proj 0) (pairTerms y x) y) := eqRefl _
  have eval := twoLaw (iterate skip) (.var z) c
    (show D T Γ (graph (pair (.proj 0) (.proj 1)) (pairTerms y x) s) from hs)
  exact iffTrans (Iteration.oneRead finalTest out (mp ((under T _).iff_mpr (more eval)) hz))
    (reverseIff (Iteration.oneRead finalTest out hz))

theorem runFrozen (i out : Term) (h : D T Γ (graph skip (unaryTerms s) s)) :
    D T Γ (.iff (graph run (pairTerms i s) out) (graph finalTest (unaryTerms s) out)) :=
  Iteration.oneRead finalTest out (Iteration.frozen i (Iteration.toConst h))

theorem runStep (i out : Term) (h : D T Γ (graph skip (unaryTerms s) t)) :
    D T Γ (.iff (graph run (pairTerms (.succ i) s) out) (graph run (pairTerms i t) out)) := by
  apply withGraphValue (iterate skip) (pairTerms i t) _ []
  intro z _ hz
  have step := Iteration.loopStep i (.var z) (Iteration.toConst h)
  exact iffTrans (Iteration.oneRead finalTest out (mp ((under T _).iff_mpr (more step)) hz))
    (reverseIff (Iteration.oneRead finalTest out hz))

theorem compareFrozen (out : Term) (hs : D T Γ (paired y x s))
    (h : D T Γ (graph skip (unaryTerms s) s)) :
    D T Γ (.iff (graph compareWords (pairTerms y x) out) (graph finalTest (unaryTerms s) out)) :=
  iffTrans (compareRun out hs) (runFrozen y out h)

theorem emptyLeft (x : Term) :
    D T Γ (graph compareWords (pairTerms .zero x) .zero) := by
  apply withGraphValue (pair (.proj 0) (.proj 1)) (pairTerms .zero x) _ []
  intro s _ hs
  have hy := ((pairRead .zero x (.var s)).mp hs).1
  exact mp ((under T _).iff_mpr (compareFrozen .zero hs (skipEmptyLeft hy))) (finalEmptyLeft hy)

theorem emptyRight (y : Term) :
    D T Γ (graph compareWords (pairTerms (.succ y) .zero) (.num 1)) := by
  apply withGraphValue (pair (.proj 0) (.proj 1)) (pairTerms (.succ y) .zero) _ []
  intro s _ hs
  obtain ⟨hy,hx⟩ := (pairRead (.succ y) .zero (.var s)).mp hs
  exact mp ((under T _).iff_mpr (compareFrozen (.num 1) hs (skipEmptyRight hy hx)))
    (finalEmptyRight hy hx)

section Nonempty
variable (ha : D T Γ (graph first (unaryTerms y) a))
    (hb : D T Γ (graph first (unaryTerms x) b))
include ha hb

theorem different (ne : D T Γ (.neg (.eq a b))) :
    D T Γ (.iff (graph compareWords (pairTerms (.succ y) (.succ x)) (.num 1)) (.lt a b)) := by
  apply withGraphValue (pair (.proj 0) (.proj 1)) (pairTerms (.succ y) (.succ x)) _ []
  intro s _ hs
  obtain ⟨hy,hx⟩ := (pairRead (.succ y) (.succ x) (.var s)).mp hs
  have stop := skipDifferent hy hx (more ha) (more hb) (more ne)
  exact iffTrans (compareFrozen (.num 1) hs stop) (finalHeads hy hx (more ha) (more hb))

theorem differentNotLess (ne : D T Γ (.neg (.eq a b))) (hn : D T Γ (.neg (.lt a b))) :
    D T Γ (graph compareWords (pairTerms (.succ y) (.succ x)) .zero) := by
  apply withGraphValue (pair (.proj 0) (.proj 1)) (pairTerms (.succ y) (.succ x)) _ []
  intro s _ hs
  obtain ⟨hy,hx⟩ := (pairRead (.succ y) (.succ x) (.var s)).mp hs
  have stop := skipDifferent hy hx (more ha) (more hb) (more ne)
  exact mp ((under T _).iff_mpr (compareFrozen .zero hs stop))
    (finalNotLess hy hx (more ha) (more hb) (more hn))

theorem equalStep (out : Term) (eq : D T Γ (.eq a b))
    (hu : D T Γ (graph second (unaryTerms y) u))
    (hv : D T Γ (graph second (unaryTerms x) v))
    (ht : D T Γ (paired u v t)) :
    D T Γ (.iff (graph compareWords (pairTerms (.succ y) (.succ x)) out)
      (graph run (pairTerms y t) out)) := by
  apply withGraphValue (pair (.proj 0) (.proj 1)) (pairTerms (.succ y) (.succ x)) _ []
  intro s _ hs
  obtain ⟨hy,hx⟩ := (pairRead (.succ y) (.succ x) (.var s)).mp hs
  have step := skipEqual hy hx (more ha) (more hb) (more eq) (more hu) (more hv) (more ht)
  exact iffTrans (compareRun out hs) (runStep y out step)

end Nonempty

/-! ## Range of the comparator -/

section Bits
variable {m k : Nat} {p q : PR m} {us : Fin m → Term}

private def binary (p : PR m) (us : Fin m → Term) : L2.Form :=
  .or (graph p us .zero) (graph p us (.num 1))

private theorem last {r : L2.Form} : D T (Γ ++ [r]) r :=
  hyp (List.mem_append_right _ (List.mem_singleton_self _))

private theorem binaryOf {f : PR k} {vs : Fin k → Term}
    (law : ∀ t, D T Γ (.iff (graph p us t) (graph f vs t))) (h : D T Γ (binary f vs)) :
    D T Γ (binary p us) := by
  let H := under T Γ
  exact H.mp (H.or_elim
    (H.imp_syl (H.iff_mpr (law .zero)) (H.or_inl_imp _ _))
    (H.imp_syl (H.iff_mpr (law (.num 1))) (H.or_inr_imp _ _))) h

private theorem binaryChoose (z : PR m) (hp : D T Γ (binary p us))
    (hq : D T Γ (binary q us)) : D T Γ (binary (chooseZero z p q) us) := by
  let H := under T Γ
  refine H.mp (H.or_elim (p:=graph z us .zero) (q:=.neg (graph z us .zero)) ?_ ?_) (H.imp_id _)
  · exact introImp (binaryOf (fun t => chooseZeroBranch p q t last) (more hp))
  · exact introImp (binaryOf (fun t => chooseNonzeroBranch p q t last) (more hq))

private theorem bitOfBinary (h : D T Γ (binary p us)) : D T Γ (isBit p us) := by
  refine iffIntro (introImp ?_) h
  let Δ := Γ ++ [graph p us (.num 1)]
  have eq : D T Δ (.imp (graph p us .zero) (.eq (.num 1) .zero)) :=
    introImp (compileFunctional p _ us _ _ (more last) last)
  exact mp ((under T Δ).contrapos eq) (lift (.ax (.pa1 .zero)))

private theorem finalBinary (us : Fin 1 → Term) : D T Γ (binary finalTest us) := by
  have z : D T Γ (binary .zero us) := (under T Γ).or_inl (eqRefl _)
  have o : D T Γ (binary (inc .zero) us) :=
    (under T Γ).or_inr (incValue (x:=.zero) (ts:=us) (a:=.zero) (eqRefl _))
  exact binaryChoose leftCode z (binaryChoose rightCode o
    (binaryChoose (sub (hd rightCode) (hd leftCode)) z o))

theorem finalBit (us : Fin 1 → Term) : D T Γ (isBit finalTest us) :=
  bitOfBinary (finalBinary us)

theorem compareBit (y x : Term) : D T Γ (isBit compareWords (pairTerms y x)) := by
  let p : PR 2 := two (iterate skip) (.proj 0) (pair (.proj 0) (.proj 1))
  apply bitOfBinary
  apply withGraphValue p (pairTerms y x) _ []
  intro v _ h
  exact binaryOf (fun t => Iteration.oneRead finalTest t h) (finalBinary _)

end Bits


end Aperture.Graded.Port.Numerical.WordStep
