import GradedClocks.ClosedOpening.TypedFactor

namespace Aperture.Graded.Port
open Aperture.Graded Aperture.Graded.Raw
set_option autoImplicit false

variable {n d : Nat}

/-- Use the verified local encoder receipts to emit a checked static
strategy *without* re-decoding its large numeric type payloads.
Proof fields erase at runtime; the actual board acceptance equation
is carried by each constructor. -/
def TypedFactor.emitAt :
    {q : Plan} → {t : FactorPlan} → (h : TypedFactor n q t) → h.width≤d →
    Static n d q
  | q, _, .pick (i:=i) hq hi, hd=>
    .pick i (Plan.pickDigit q i) (Plan.buildPick (hq.validAt hd) hi)
  | q, _, .bind hq hb hf hc p, hd=>by
    simp only [TypedFactor.width,Nat.max_le] at hd
    exact .bind Plan.bindDigit (Plan.buildBind (hq.validAt hd.1) hb hf hc
      (p.coreValid.validAt (Nat.le_trans p.localWidth hd.2))) (emitAt p hd.2)
  | q, _, .feed (a:=a) hq hb hf ha hp hv, hd=>by
    simp only [TypedFactor.width,Nat.max_le] at hd
    have hz : q.depth≤d+1 := by have := hd.1; unfold Plan.width at this; omega
    exact .feed (Plan.feedDigit d a)
      (Plan.buildFeed a (hq.validAt hd.1) hb hf ha hz hd.2.1
        (hp.coreValid.validAt (Nat.le_trans hp.localWidth hd.2.2.1))
        (hv.coreValid.validAt (Nat.le_trans hv.localWidth hd.2.2.2)))
      (emitAt hp hd.2.2.1) (emitAt hv hd.2.2.2)
  | q, _, .seal (f:=f) (a:=a) (b:=b) hq hb hf hsf hsa hla hm he hfb hp, hd=>by
    simp only [TypedFactor.width,Nat.max_le] at hd
    have hz : q.depth≤d+1 := by have := hd.1; unfold Plan.width at this; omega
    have hcan : q.canSeal n d f a b=true := by
      unfold Plan.canSeal
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨Form.checked.mpr ⟨hsa,hla,hd.2.2.1⟩,hm⟩,he⟩
    have hw := Form.fitsWire (a:=b) hd.2.2.2.1
    exact .seal (Plan.sealDigit d f a) ⟨d,b.wire,hw⟩
      (Plan.buildSeal f a b (hq.validAt hd.1) hb hf hz hsf hd.2.1
        hsa hd.2.2.1 hfb (hp.coreValid.validAt (Nat.le_trans hp.localWidth hd.2.2.2.2))
        hcan hw) (emitAt hp hd.2.2.2.2)
  | q, _, .replay (f:=f) (b:=b) hq hb hf hsf hz hm he hfb hp, hd=>by
    simp only [TypedFactor.width,Nat.max_le] at hd
    have hz' : q.depth≤d+1 := by have := hd.1; unfold Plan.width at this; omega
    have hcan : q.canReplay f b=true := by simp [Plan.canReplay,hz,hm,he]
    exact .replay (Plan.replayDigit d f)
      (Plan.buildReplay f b (hq.validAt hd.1) hb hf hz' hsf hd.2.1 hfb
        (hp.coreValid.validAt (Nat.le_trans hp.localWidth hd.2.2)) hcan) (emitAt hp hd.2.2)

/-- No runtime decoding of factor digit payloads in the fast emission:
the checked strategy can still be replayed on the actual physical board
using strategyStep and strategyPlay. The numerical width is selected
once from the finite checked plan, then retained throughout execution. -/
def FactorPlan.fastLaunch (n : Nat) (t : FactorPlan) :
    Option (Sigma fun d=>Static n d (Plan.initial t.height)) := do
  let h ← t.check n (Plan.initial t.height)
  let d := h.width
  some ⟨d,h.emitAt (Nat.le_refl _)⟩

theorem FactorPlan.fastLaunchComplete {p : Nat} {t : FactorPlan}
    (h : TypedFactor n (Plan.initial p) t) : ∃ root, t.fastLaunch n=some root := by
  obtain ⟨k,hk⟩ := FactorPlan.checkComplete h.initialAtHeight
  exact ⟨⟨k.width,k.emitAt (Nat.le_refl _)⟩,by simp [FactorPlan.fastLaunch,hk]⟩

#print axioms TypedFactor.emitAt
#print axioms FactorPlan.fastLaunchComplete
end Aperture.Graded.Port
