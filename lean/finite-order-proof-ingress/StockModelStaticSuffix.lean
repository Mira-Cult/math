import StockModelStaticPlanTick
import StockPRARawAppend

/-! First-return transport for the actual static compiler runner. It is
never sound to run a child for its full top-level padded quota under a
nonempty saved continuation; actual pre-return edges are lifted instead. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelStaticSuffix
open Bridge Code
open StockSponsor.Static (tick)
open StockModelStaticPlanTick (unfold_tick launch)
open StockRawAppend (app app_cons app_zero)
open StockPairRaw (cons_eta)
variable {M : Type} [Ops M] [Model M]

def host (s k : M) := pairN (app (F s) k) (G s)

theorem launches (entry : PR 1) (x k : M) :
    host (launch entry x Z) k = launch entry x k := by
  unfold host launch
  rw [fstPair,sndPair,app_cons,app_zero]

theorem ends (y k : M) : host (pairN Z y) k = pairN k y := by
  unfold host
  rw [fstPair,sndPair,app_zero]

theorem active (entry turn : PR 1) (s k : M) (live : F s ≠ Z) :
    at1 (tick entry turn) (host s k) = host (at1 (tick entry turn) s) k := by
  let p := head (F s)
  let t := tail (F s)
  let a := G s
  have s0 : s = pairN (consN p t) a := by
    unfold p t a
    rw [cons_eta _ live]
    exact (StockPairRaw.pair_eta s).symm
  have eq : host (pairN (consN p t) a) k = pairN (consN p (app t k)) a := by
    rw [host,fstPair,sndPair,app_cons]
  rw [s0,eq,unfold_tick,unfold_tick]
  simp only [fstPair,sndPair,headCons,tailCons]
  rw [condNZ (show consN p (app t k) ≠ Z from Equations.nz _),
      condNZ (show consN p t ≠ Z from Equations.nz _)]
  by_cases final : F (at1 turn (pairN p a)) = Z
  · rw [final,condZ,condZ,host,fstPair,sndPair]
  · rw [condNZ final,condNZ final]
    unfold host launch
    rw [fstPair,sndPair,app_cons,app_cons]

theorem prefix_runs (entry turn : PR 1) (s k n : M)
    (pre : ∀ i : M, S i ≤ₚ n → F (run (tick entry turn) i s) ≠ Z) :
    run (tick entry turn) n (host s k) = host (run (tick entry turn) n s) k := by
  let T := tick entry turn
  refine Model.induction (fun i => i ≤ₚ n →
    run T i (host s k) = host (run T i s) k) ?_ ?_ ?_ n (leR _)
  · unfold host app StockRawAppend.table StockRawAppend.flow run LEq
    pra_matrix
  · intro _
    rw [runZ,runZ]
  · intro i prior room
    rw [runS,runS,prior (leTrans (leStep _) room)]
    exact active entry turn _ _ (pre i room)

theorem returns (entry turn : PR 1) (x y n k : M)
    (pre : ∀ i : M, S i ≤ₚ n → F (run (tick entry turn) i (launch entry x Z)) ≠ Z)
    (last : run (tick entry turn) n (launch entry x Z) = pairN Z y) :
    run (tick entry turn) n (launch entry x k) = pairN k y := by
  rw [← launches entry x k,prefix_runs _ _ _ _ _ pre,last,ends]

#print axioms active
#print axioms returns
end Aperture.PRA.StockModelStaticSuffix
