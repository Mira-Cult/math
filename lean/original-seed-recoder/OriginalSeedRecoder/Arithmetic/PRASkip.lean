import OriginalSeedRecoder.Arithmetic.PRADigits

/-!
Cancellation of a common leading letter for the public word comparator.
In particular the extra grade prefix of the dynamic recognizer does not
alter any comparison. No validity assumptions are made on the two words.
-/
namespace Aperture.PRA.Specialize
open Bridge Code Exec
variable {M : Type} [Ops M] [Model M]

/-- Inverse on all numbers. The diagonal argument is also used in the
    sibling certificate library's ZeroTree.lean. -/
theorem decode (x : M) : pairN (F x) (G x) = x := by
  refine Model.induction (fun i => pairN (F i) (G i) = i) (by pra_matrix) ?_ ?_ x
  · rw [fstZ,sndZ,pairN,addZ,addZ,triZ]
  · intro i ih
    unfold pairN at ih
    rcases casesZS (F i) with e|⟨k,e⟩
    · rw [e,addZero] at ih
      have j : tri (S (G i)) = S i := by rw [triS,ih]
      rw [fstS,sndSHit _ j,condZ,pairN,addZ,addZ,j]
    · rw [e,addSucc] at ih
      have u : S (G i) ≤ₚ S (k ⊕ₚ G i) := leSucc (leParts' _ _)
      have j : tri (S (G i)) ≠ S i := by
        intro h
        have r := leTrans (triMono u) (leParts _ (G i))
        rw [ih,h] at r
        exact notLT _ r
      rw [fstS,sndSMiss _ j,condS,e,predS,pairN,addS,addS,ih]

theorem split (x : M) : x = Z ∨ ∃ a t, x = consN a t := by
  rcases casesZS x with h|⟨y,rfl⟩
  · exact .inl h
  · exact .inr ⟨F y, G y, congrArg S (decode y).symm⟩

theorem skipPair (v w : M) :
    at1 skip (pairN v w) = pairN v w ∨ F (at1 skip (pairN v w)) <ₚ v := by
  rcases split v with rfl|⟨a,u,rfl⟩
  · left; unfold at1 skip; simp only [push,Fin.cases_zero,pra_eval]
  rcases split w with rfl|⟨b,t,rfl⟩
  · exact .inl (skipStop _ _)
  by_cases e : a = b
  · subst b
    right; rw [skipEq,fstPair]
    exact consGrows a u
  · left
    unfold at1 skip
    simp only [push,Fin.cases_zero,pra_eval,pra_exec,eqvMiss _ _ e,consN,head]

theorem skipProgress (s : M) :
    at1 skip s = s ∨ F (at1 skip s) <ₚ F s := by
  have h := skipPair (F s) (G s)
  rw [decode] at h
  exact h

theorem enough (v w : M) :
    at1 skip (run skip v (pairN v w)) = run skip v (pairN v w) := by
  let f := fun i => run skip i (pairN v w)
  have t : ∀ i, at1 skip (f i) = f i ∨ i ⊕ₚ F (f i) ≤ₚ v := by
    refine Model.induction (fun i => at1 skip (f i) = f i ∨ i ⊕ₚ F (f i) ≤ₚ v)
      (by unfold f; pra_matrix) ?_ ?_
    · right; rw [addZero]; simp only [f,runZ,fstPair]; exact leR _
    · intro i ih
      have e : f (S i) = at1 skip (f i) := runS ..
      rw [e]
      rcases skipProgress (f i) with st|lt
      · left; rw [st,st]
      · rcases ih with st|b
        · rw [st] at lt; exact False.elim (notLT _ lt)
        · right
          rw [addSucc,← addS]
          exact leTrans (leAddLeft i lt) b
  rcases t v with st|b
  · exact st
  · rcases skipProgress (f v) with st|lt
    · exact st
    · have u := leTrans (leAddLeft v lt) b
      rw [addS] at u
      exact False.elim (notLT _ (leTrans (leSucc (leParts _ _)) u))

theorem words (v w : M) :
    at2 compareWords v w = at1 finalTest (run skip v (pairN v w)) := by
  unfold at2 compareWords
  simp only [pra_eval,push,Fin.cases_zero];rfl

theorem cancel (g v w : M) :
    at2 compareWords (consN g v) (consN g w) = at2 compareWords v w := by
  rw [words,words,consN,History.runFirst]
  rw [show at1 skip (pairN (S (pairN g v)) (consN g w)) = pairN v w from skipEq g v w]
  rw [pad (n:=v) (s:=pairN v w) rfl (enough v w) (sndSmall g v)]

theorem comparePair (g v w a b : M) :
    less (pairN g v) (pairN g w) a b = less v w a b := by
  rcases leOrLt w v with h|h
  · have k := leTrans (leAddRight (triMono (leAddLeft g h)) w) (leAddLeft _ h)
    rw [large h]; exact large k _ _
  · have s := leTrans (leStep _) h
    have k := leTrans (leAddLeft (tri (g ⊕ₚ v)) h)
      (leAddRight (triMono (leAddLeft g s)) w)
    rw [addS] at k
    rw [small h]; exact small k _ _

#print axioms cancel
end Aperture.PRA.Specialize
