import GradedClockArithmetic.ClosedOpening.ModelCertificate

/-! Successful prior-row searches return a strictly earlier checked
suffix, uniformly in arbitrary model proof-table codes. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.FoldModel
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Arithmetic
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

theorem scanEval (p : PR 2) (s : M) :
    at1 (scanPR p) s = cond (G s) s
      (eqv (at2 p (F s) (head (G s))) O s (pairN (F s) (tail (G s)))) := by
  unfold at1 scanPR
  simp only [chooseE,eqvE,twoE,constE,pairE,headE,tailE,clock_model,
    Equations.proj,Aperture.PRA.push,Fin.cases_zero]
  rfl

theorem scanProgress (p : PR 2) (s : M) :
    at1 (scanPR p) s = s ∨ G (at1 (scanPR p) s) <ₚ G s := by
  rw [scanEval]
  rcases splitWord (G s) with e | ⟨a,t,e⟩
  · rw [e,condZ]
    exact .inl rfl
  · rw [e,condNZ (show consN a t ≠ Z from Equations.nz _),headCons,tailCons]
    by_cases h : at2 p (F s) a = O
    · rw [eqvHit _ _ h]; exact .inl rfl
    · rw [eqvMiss _ _ h,sndPair]; exact .inr (consGrows _ _)

theorem scanStable (p : PR 2) (x t : M) :
    at1 (scanPR p) (run (scanPR p) t (pairN x t)) = run (scanPR p) t (pairN x t) := by
  have h : ∀ s : M, at1 (scanPR p) s = s ∨
      at1 second (at1 (scanPR p) s) <ₚ at1 second s := scanProgress p
  have v := measureEnough (scanPR p) second h (pairN x t)
  change at1 (scanPR p) (run (scanPR p) (G (pairN x t)) (pairN x t)) = run (scanPR p) (G (pairN x t)) (pairN x t) at v
  rw [sndPair] at v
  exact v

theorem scanStepInv (n d : Nat) (p : PR 2) (s : M)
    (hv : verify n d (G s) = O) :
    F (at1 (scanPR p) s) = F s ∧
      G (at1 (scanPR p) s) ≤ₚ G s ∧ verify n d (G (at1 (scanPR p) s)) = O := by
  rw [scanEval]
  rcases splitWord (G s) with e | ⟨a,t,e⟩
  · rw [e,condZ,←e]
    exact ⟨rfl,leR _,hv⟩
  · rw [e,condNZ (show consN a t ≠ Z from Equations.nz _),headCons,tailCons]
    by_cases h : at2 p (F s) a = O
    · rw [eqvHit _ _ h]
      rw [← e]
      exact ⟨rfl,leR _,hv⟩
    · rw [eqvMiss _ _ h,fstPair,sndPair]
      have v := hv
      rw [e,verifyCons] at v
      have rule : at2 (Fold.rulePR n d) a t = O := by
        by_cases good : at2 (Fold.rulePR n d) a t = O
        · exact good
        · rw [eqvMiss _ _ good] at v
          exact False.elim (Equations.nz _ v.symm)
      rw [eqvHit _ _ rule] at v
      exact ⟨rfl,leTrans (leStep _) (consGrows a t),v⟩

theorem scanInv (n d : Nat) (p : PR 2) (x t i : M) (hv : verify n d t = O) :
    let s := run (scanPR p) i (pairN x t)
    F s = x ∧ G s ≤ₚ t ∧ verify n d (G s) = O := by
  let f := fun j => run (scanPR p) j (pairN x t)
  refine Model.induction (fun j => F (f j) = x ∧ G (f j) ≤ₚ t ∧ verify n d (G (f j)) = O)
    (by unfold f verify; pra_matrix) ?_ ?_ i
  · simp only [f,runZ,fstPair,sndPair]
    exact ⟨True.intro,leR _,hv⟩
  · intro j ih
    have s := scanStepInv n d p (f j) ih.2.2
    change F (f (S j)) = x ∧ G (f (S j)) ≤ₚ t ∧ verify n d (G (f (S j))) = O
    have e : f (S j) = at1 (scanPR p) (f j) := runS _ _ _
    rw [e]
    exact ⟨s.1.trans ih.1,leTrans s.2.1 ih.2.1,s.2.2⟩

theorem anyEval (p : PR 2) (x t : M) :
    at2 (Fold.anyPR p) x t = at1 liveTest (run (scanPR p) t (pairN x t)) := by
  change at2 (one liveTest (two (iterate (scanPR p)) (.proj 1)
    (pair (.proj 0) (.proj 1)))) x t = _
  unfold at2
  rw [oneE,twoE,pairE,iterE]
  simp only [Equations.proj]
  rfl

theorem liveRead (s : M) :
    at1 liveTest s = O ↔ G s ≠ Z := by
  unfold at1 liveTest
  simp only [clock_model,pra_eval,Aperture.PRA.push,Fin.cases_zero]
  rcases casesZS (G s) with e | ⟨a,e⟩
  · rw [e,condZ]
    exact iff_of_false (fun h => Equations.nz _ h.symm) (fun h => h rfl)
  · rw [e,condS]
    exact iff_of_true rfl (Equations.nz _)

/-- The actual successful search produces an earlier *certificate
table*, rather than a standard external list position. -/
theorem priorWitness (n d : Nat) (p : PR 2) (x t : M)
    (hv : verify n d t = O) (h : at2 (Fold.anyPR p) x t = O) :
    ∃ u, u ≠ Z ∧ u ≤ₚ t ∧ verify n d u = O ∧ at2 p x (head u) = O ∧
      certified n d (head u) u := by
  let s := run (scanPR p) t (pairN x t)
  have inv := scanInv n d p x t t hv
  have nz : G s ≠ Z := (liveRead s).mp ((anyEval p x t).symm ▸ h)
  have stable := scanStable p x t
  change at1 (scanPR p) s = s at stable
  rw [scanEval,condNZ nz] at stable
  have ok : at2 p x (head (G s)) = O := by
    by_cases good : at2 p x (head (G s)) = O
    · exact good
    apply False.elim
    have bad' : at2 p (F s) (head (G s)) ≠ O := by rw [inv.1]; exact good
    rw [eqvMiss _ _ bad'] at stable
    have eq := congrArg G stable
    rw [sndPair] at eq
    have lt := Aperture.PRA.Packed.Rows.shortTail nz
    rw [eq] at lt
    exact notLT _ lt
  refine ⟨G s,nz,inv.2.1,inv.2.2,ok,?_⟩
  unfold certified
  rw [certificateEval,condNZ nz,eqvHit _ _ rfl]
  exact inv.2.2

#print axioms priorWitness
end Aperture.Graded.Port.Numerical.FoldModel
