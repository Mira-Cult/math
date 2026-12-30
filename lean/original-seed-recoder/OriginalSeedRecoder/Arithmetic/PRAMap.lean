import OriginalSeedRecoder.Arithmetic.PRARows

/-!
An accumulator with a single cons per tick effects a reverse tabulation.
Two such passes, with the identity on the second, restore every original
index. This is a statement about each (also nonstandard) model index.
-/
namespace Aperture.PRA

variable {M : Type} [Ops M] [Model M]

omit [Model M] in
theorem Term.substTerm {f g : M → M} (h : Term f) (t : Term g) :
    Term fun i => f (g i) := by
  induction h with
  | arg => exact t
  | par c => exact .par _
  | call f _ ih => exact .call f ih

namespace Rows
open Bridge Exec
variable {i j n w : M} {f a : M → M}

structure Tabulates (a f : M → M) : Prop where
  term : Term a
  base : a Z = Z
  step : ∀ i, a (S i) = consN (f i) (a i)

theorem Tabulates.size (t : Tabulates a f) (n : M) : width (a n) = n := by
  refine Model.induction (fun i => width (a i) = i)
    (.eq (t.term.un widthCode) .arg) ?_ ?_ n
  · rw [t.base,widthNil]
  · intro i ih;rw [t.step,widthCons,ih]

theorem Tabulates.after (t : Tabulates a f) (h : j ≤ₚ n) :
    drop j (a n) = a (n ⊖ₚ j) := by
  refine Model.induction (fun i => i ≤ₚ n → drop i (a n) = a (n ⊖ₚ i))
    (.imp (by pra_matrix) (.eq (by pra_matrix) (t.term.substTerm (by pra_matrix)))) ?_ ?_ j h
  · intro _;rw [dropZ,subZ]
  · intro i ih hi
    rw [dropS,ih (leTrans (leStep _) hi),ltDiff hi,t.step,tailCons]

theorem Tabulates.atIndex (t : Tabulates a f) (h : j <ₚ n) :
    slot j (a n) = f (n ⊖ₚ S j) := by
  change head (drop j (a n)) = _
  rw [t.after (leTrans (leStep _) h),ltDiff h,t.step,headCons]

theorem reflectLt (h : i <ₚ n) : n ⊖ₚ S i <ₚ n := by
  have e := invSub _ _ h
  rw [addSucc,← addS] at e
  exact leTrans (leParts' _ _) (show i ⊕ₚ S (n ⊖ₚ S i) ≤ₚ n by rw [e];exact leR _)

theorem reflectTwice (h : i <ₚ n) : n ⊖ₚ S (n ⊖ₚ S i) = i := by
  have e := invSub _ _ h
  rw [addSucc,← addS] at e
  exact (congrArg (fun a => a ⊖ₚ S (n ⊖ₚ S i)) e.symm).trans (cancelRight _ _)

theorem reverseStepAll (x y : M) :
    at1 reverseStep (pairN x y) = pairN (tail x) (consN (head x) y) := by
  unfold at1 reverseStep Code.revStep consN
  simp only [push,Fin.cases_zero,pra_eval]
  unfold at1;rw [Equations.proj];rfl

theorem rollSpec (i w : M) : roll i w = pairN (drop i w) (G (roll i w)) := by
  refine Model.induction (fun j => roll j w = pairN (drop j w) (G (roll j w)))
      (by pra_matrix) ?_ ?_ i
  · simp only [roll,runZ,sndPair,dropZ]
  · intro j ih
    rw [show roll (S j) w = at1 reverseStep (roll j w) from runS _ _ _,ih,
      reverseStepAll,sndPair,dropS]

theorem reverseRows (w : M) :
    Tabulates (fun i => at2 (Code.revMap (.proj 0)) i w) (fun i => slot i w) := by
  refine ⟨by pra_matrix,?_,?_⟩
  · rw [reverseMany,roll,runZ,sndPair]
  · intro i
    rw [reverseMany,reverseMany,
      show roll (S i) w = at1 reverseStep (roll i w) from runS _ _ _,rollSpec i w,
      reverseStepAll,sndPair,sndPair];rfl

def complete (a : M → M) (n : M) := at2 (Code.revMap (.proj 0)) n (a n)

theorem Tabulates.completeWidth (_t : Tabulates a f) (n : M) :
    width (complete a n) = n := (reverseRows _).size n

theorem Tabulates.completeSlot (t : Tabulates a f) (h : i <ₚ n) :
    slot i (complete a n) = f i := by
  unfold complete
  exact ((reverseRows (a n)).atIndex h).trans
    ((t.atIndex (reflectLt h)).trans (congrArg f (reflectTwice h)))

def tabulateCode (f : PR 2) : PR 2 :=
  .recN .zero (Code.inc (Code.pair (Code.two f (.proj 1) (.proj 2)) (.proj 0)))

theorem tabulates (f : PR 2) (x : M) :
    Tabulates (fun i => at2 (tabulateCode f) i x) (fun i => at2 f i x) := by
  refine ⟨by pra_matrix,?_,?_⟩
  · unfold at2 tabulateCode;rw [Equations.recZ,Equations.zero]
  · intro i;unfold at2 tabulateCode
    rw [Equations.recS,incE,pairE,twoE,Equations.proj,Equations.proj,Equations.proj];rfl

def make (f : PR 2) : PR 2 := Code.two (Code.revMap (.proj 0)) (.proj 0)
    (Code.two (tabulateCode f) (.proj 0) (.proj 1))

theorem makeE (f : PR 2) (n x : M) :
    at2 (make f) n x = complete (fun i => at2 (tabulateCode f) i x) n := by
  unfold at2 make
  rw [twoE,twoE,Equations.proj,Equations.proj];rfl

theorem makeWidth (f : PR 2) (n x : M) : width (at2 (make f) n x) = n := by
  rw [makeE]; exact (tabulates f x).completeWidth n

theorem makeSlot (f : PR 2) (x : M) (h : i <ₚ n) : slot i (at2 (make f) n x) = at2 f i x := by
  rw [makeE];exact (tabulates f x).completeSlot h

#print axioms makeSlot
end Rows
end Aperture.PRA
