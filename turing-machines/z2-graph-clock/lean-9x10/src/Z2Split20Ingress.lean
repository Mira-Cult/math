import Z2Split20StockCaller
import Z2Split20RefundCaller
import Z2Split20Canonical
namespace Z2Split20Ingress
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2Split20Cold
open Z2CanonicalCut Z2RefundLink Z2Prelude93DonorAdmission
open Z2Split20RefundCaller (outPaint)

theorem canonicalPaint {t : Int → Nat} {a : Nat → Int} {w : Nat}
    (g : Canonical t a w) :
    Z2Split20Stock.paint t = Z2Split20Canonical.paint t := by
  funext x
  by_cases far : x < -1
  · simp [Z2Split20Stock.paint,Z2Split20Canonical.paint,g.farLeft x far,
      Z2Split20Stock.color,Z2Split20Canonical.color]
  by_cases past : a w ≤ x
  · simp [Z2Split20Stock.paint,Z2Split20Canonical.paint,g.eof x past,
      Z2Split20Stock.color,Z2Split20Canonical.color]
  rcases g.cover x (by rw [g.root]; omega) (by omega) with ⟨i,hi,atI⟩|hx|hr
  · rw [←atI]
    simp [Z2Split20Stock.paint,Z2Split20Canonical.paint,g.heading i hi,
      Z2Split20Stock.color,Z2Split20Canonical.color]
  · simp [Z2Split20Stock.paint,Z2Split20Canonical.paint,hx,
      Z2Split20Stock.color,Z2Split20Canonical.color]
  · simp [Z2Split20Stock.paint,Z2Split20Canonical.paint,hr,
      Z2Split20Stock.color,Z2Split20Canonical.color]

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
      Trace (C 11 (a w) (Z2Split20Canonical.paint t)) n
        (C 7 (p+1) (strip (outPaint v c) (p+1) c due)) [] ∧
      Z2DonorSchedule93Exact.Entry v (p+1) u c d ∧
      v p=6 ∧
      (∀ x,c<x→x<d→v x=2 ∨ v x=3) ∧
      ∀ j<n, Paid Z2Split20Cold.raw
        ((system Z2Split20Cold.raw 22).advance (C 11 (a w) (Z2Split20Canonical.paint t)) j) := by
  dsimp only
  have a0 := Z2Split20StockCaller.fromGraphCutSafe g
  have b0 := Z2Split20RefundCaller.refundNative g
  change Trace _ _ (C 17 (d-1) (Z2Split20Stock.paint (postCount t a i d))) [] at a0
  have run := a0.comp b0
  rw [canonicalPaint g.layout] at run
  have e := exactEntry g
  have oldEntry := Z2Prelude93DonorAdapter.adapt g.layout g.index g.above g.below e
  refine ⟨_,run,oldEntry,e.pivotHeader,?_,fun _ hi=>run.paid_before rfl hi⟩
  intro x lo hi
  rw [e.lastBody x lo hi]
  exact g.layout.body i g.index x lo (by have := g.below; omega)

end Z2Split20Ingress
#print axioms Z2Split20Ingress.fromGraphToDonor
