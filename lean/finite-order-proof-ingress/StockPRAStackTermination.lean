import StockPRAStackTick

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockStackTermination
open Bridge Code
open StockStackTick (workCost tick_decreases tick_freeze)
open StockStackGo (out_job price_add)
open StockStackScore (work scorePR score_exact score_least)
open StockPairRaw (cons_eta)
open StockBoundedFold (out_cons)
open StockWorkWeight (job job_pos twice)

variable {M : Type} [Ops M] [Model M]

theorem score_uncons (w : M) (h : w ≠ Z) :
    workCost w = StockStackScore.score (head w) ⊕ₚ workCost (tail w) := by
  conv => lhs; rw [← cons_eta w h]
  unfold workCost StockStackGo.Q
  rw [out_cons scorePR,score_exact]

theorem nonempty_cost (w : M) (h : w ≠ Z) : O ≤ₚ workCost w := by
  rw [score_uncons w h]
  exact leTrans (score_least _) (leParts _ _)

theorem run_cost (s n : M) :
    F (run StockSponsor.Number.tick n s) ≠ Z →
    workCost (F (run StockSponsor.Number.tick n s)) ⊕ₚ n ≤ₚ workCost (F s) := by
  refine Model.induction (fun i => F (run StockSponsor.Number.tick i s) ≠ Z →
    workCost (F (run StockSponsor.Number.tick i s)) ⊕ₚ i ≤ₚ workCost (F s)) ?_ ?_ ?_ n
  · unfold workCost StockStackGo.Q StockBoundedFold.out StockBoundedFold.scan LEq
    pra_matrix
  · rw [runZ,addZ]
    intro _
    exact leR _
  · intro i old
    rw [runS]
    let u := run StockSponsor.Number.tick i s
    intro nz
    have live : F u ≠ Z := fun z => nz (tick_freeze u z ▸ z)
    rw [addS,← addSucc]
    exact leTrans (leAddRight (tick_decreases u live) i) (old live)

theorem empty_after_bound (s : M) :
    F (run StockSponsor.Number.tick (workCost (F s)) s) = Z := by
  let lim := workCost (F s)
  let q := F (run StockSponsor.Number.tick lim s)
  by_cases nz : q = Z
  · exact nz
  exfalso
  have e := run_cost s lim nz
  have e0 : S Z ⊕ₚ lim = S lim := by rw [addSucc,addZero]
  have s1 := leAddRight (nonempty_cost q nz) lim
  change S Z ⊕ₚ lim ≤ₚ _ at s1
  rw [e0] at s1
  exact notLT lim (leTrans s1 e)

theorem positive_singleton_exact (x g : M) (nz : x ≠ Z) :
    F (run StockSponsor.Number.tick (x ⊕ₚ x) (pairN (consN (work x g) Z) Z)) = Z := by
  let s := pairN (consN (work x g) Z) Z
  have e : workCost (F s) = x ⊕ₚ x := by
    dsimp only [s]
    rw [fstPair]
    change StockStackGo.Q (consN (work x g) Z) = _
    rw [out_job,job_pos x nz,twice]
    have zz : StockStackGo.Q (Z : M) = Z := by
      unfold StockStackGo.Q StockBoundedFold.out StockBoundedFold.scan
      rw [runZ,sndPair]
    rw [zz,addZ]
  have h := empty_after_bound s
  rw [e] at h
  exact h

#print axioms run_cost
#print axioms positive_singleton_exact
end Aperture.PRA.StockStackTermination
