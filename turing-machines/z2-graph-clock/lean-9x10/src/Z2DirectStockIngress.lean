import Z2DirectStockStockCaller
import Z2DirectStockRefundCaller
import Z2DirectStockCanonical
namespace Z2DirectStockIngress
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DirectStockCold
open Z2CanonicalCut Z2RefundLink Z2Prelude93DonorAdmission
open Z2DirectStockRefundCaller (outPaint)

theorem canonicalPaint {t : Int → Nat} {a : Nat → Int} {w : Nat}
    (g : Canonical t a w) :
    Z2DirectStockStock.paint t = Z2DirectStockCanonical.paint t := by
  funext x
  by_cases far : x < -1
  · simp [Z2DirectStockStock.paint,Z2DirectStockCanonical.paint,g.farLeft x far,
      Z2DirectStockStock.color,Z2DirectStockCanonical.color]
  by_cases past : a w ≤ x
  · simp [Z2DirectStockStock.paint,Z2DirectStockCanonical.paint,g.eof x past,
      Z2DirectStockStock.color,Z2DirectStockCanonical.color]
  rcases g.cover x (by rw [g.root]; omega) (by omega) with ⟨i,hi,atI⟩|hx|hr
  · rw [←atI]
    simp [Z2DirectStockStock.paint,Z2DirectStockCanonical.paint,g.heading i hi,
      Z2DirectStockStock.color,Z2DirectStockCanonical.color]
  · simp [Z2DirectStockStock.paint,Z2DirectStockCanonical.paint,hx,
      Z2DirectStockStock.color,Z2DirectStockCanonical.color]
  · simp [Z2DirectStockStock.paint,Z2DirectStockCanonical.paint,hr,
      Z2DirectStockStock.color,Z2DirectStockCanonical.color]

/-- Actual nonwarm canonical cut through stock and refund, with a
    separately typed strict donor entry and the original retained suffix. -/
theorem fromGraphToDonor {t : Int → Nat} {a : Nat → Int} {w i : Nat} {d : Int}
    (g : NonWarmCut t a w i d) :
    let c := a i
    let b := (offsets t c d).length
    let p := a (i-b)
    let u := a (i-b+1)
    let v := donorTape t a i d
    ∃ n,
      Trace (C 11 (a w) (Z2DirectStockCanonical.paint t)) n
        (C 7 (p+1) (strip (outPaint v c) (p+1) c due)) [] ∧
      Z2DonorSchedule93Exact.Entry v (p+1) u c d ∧
      v p=6 ∧
      (∀ x,c<x→x<d→v x=2 ∨ v x=3) ∧
      ∀ j<n, Paid Z2DirectStockCold.raw
        ((system Z2DirectStockCold.raw 22).advance (C 11 (a w) (Z2DirectStockCanonical.paint t)) j) := by
  dsimp only
  have a0 := Z2DirectStockStockCaller.fromGraphCutSafe g
  have b0 := Z2DirectStockRefundCaller.refundNative g
  change Trace _ _ (C 17 (d-1) (Z2DirectStockStock.paint (postCount t a i d))) [] at a0
  have run := a0.comp b0
  rw [canonicalPaint g.layout] at run
  have e := exactEntry g
  have oldEntry := Z2Prelude93DonorAdapter.adapt g.layout g.index g.above g.below e
  refine ⟨_,run,oldEntry,e.pivotHeader,?_,fun _ hi=>run.paid_before rfl hi⟩
  intro x lo hi
  rw [e.lastBody x lo hi]
  exact g.layout.body i g.index x lo (by have := g.below; omega)

end Z2DirectStockIngress
#print axioms Z2DirectStockIngress.fromGraphToDonor
