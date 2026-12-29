import SourceProofTransport.Lazy.StockLazyUnifiedGuardPin
import SourceProofTransport.Source.StockSourceGuardApertureTotal
import SourceProofTransport.Lazy.StockLazyTerminal

set_option warningAsError true

namespace StockLazyUnifiedGuardPublish
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockLazyUnifiedFront (Guard)
open StockTheoryLeafEnvelope (Root)
open StockLogicalInput23 (GuardBasis GuardKey)
open StockLazyUnifiedGuardPin
open StockSourceGuardTotal (K)
open StockIndexedCutTree.Full.Lift (annotateTree)

theorem variableFormula {R : Root} {k : Nat} {F : Frame} (g : Guard R k F) :
    ∃ s a, g.aperture.source.negative = E.all s a := by
  have tracked := g.sealed.actual
  rw [g.aperture.original] at tracked
  obtain ⟨u⟩ := StockSourceGuardTotal.originalGuardRecipe g.owner.source.checked tracked
  rw [u.exact]
  change ∃ s a, E.guard u.sort _ = E.all s a
  cases u.sort <;> exact ⟨_,_,rfl⟩

theorem selectedCheck {R : Root} {k : Nat} {F : Frame} (g : Guard R k F) {T : CutTree}
    (h : T.check g.aperture.source.context.length g.aperture.source.goal = true)
    (height : g.aperture.source.context.length = k) : T.check k (bracket F) = true := by
  simpa only [height,←g.aperture.exactRoof,g.live] using h

structure GuardBody {R : Root} {k : Nat} {F : Frame} (g : Guard R k F) where
  tariff : GuardBasis
  raw : CutTree
  issued : g.sealed.serveGuard g.aperture.source K = some (tariff,raw)
  body : Full.ITree k F
  rawExact : body.erase = raw
  selectedVariable : match tariff with
    | .finiteNatKit => True
    | .variable _ i => ∃ (s : Nat) (a : E) (r v : Role)
        (p : Read F r (neg (.all s a))) (q : Read F v (pos (.all s a)))
        (pinned : ForallPorts k F s a (bound (bracket F)) r v p q raw),
        p.slot = 0 ∧ q.slot = i ∧ body = pinned.body

theorem requestHeight {R : Root} {k : Nat} {F : Frame} (g : Guard R k F) :
    g.aperture.source.context.length = k := by
  have tracked := g.sealed.actual
  rw [g.aperture.original] at tracked
  obtain ⟨u⟩ := StockSourceGuardTotal.originalGuardRecipe g.owner.source.checked tracked
  rw [u.exact]
  exact g.owner.height

theorem variableBody {R : Root} {k : Nat} {F : Frame} (g : Guard R k F) {key : GuardKey}
    {i : Nat} {T : CutTree}
    (served : g.sealed.serveGuard g.aperture.source K = some (.variable key i,T))
    (checked : T.check k (bracket F) = true)
    (wellF : well k (bracket F) = true) : Nonempty (GuardBody g) := by
  obtain ⟨s,a,form⟩ := variableFormula g
  obtain ⟨negative,positive,literal⟩ := StockSourceGuardTotal.actualVariableExact g.aperture served
  simp only [g.live,form] at negative positive literal
  let p := StockLazyTerminal.exactRead 0 negative
  let q := StockLazyTerminal.exactRead i positive
  have wf := (well_iff.mp wellF) _ p.val.2.mem
  obtain ⟨tail,shape⟩ := forallLiteralShape wf (bracket F)
  let n := bound (bracket F)
  have raw : T = CutTree.fresh s a n (.allT s a (.p s n) (StockLogicalBase.embed tail)) := by
    rw [literal,shape]
    rfl
  cases raw
  let z := pinForall p.val.2 q.val.2 (g.owner.source.path ++ g.aperture.source.relativeGuardPath)
    (StockLogicalBase.embed tail) checked
  exact ⟨⟨.variable key i,_,served,z.body,z.body_exact,
    ⟨s,a,_,_,p.val.2,q.val.2,z,p.property,q.property,rfl⟩⟩⟩

theorem selectedBody {R : Root} {k : Nat} {F : Frame} (g : Guard R k F)
    (hk : 1 < k) (wellF : well k (bracket F) = true) : Nonempty (GuardBody g) := by
  obtain ⟨fee,T,served,checked⟩ := StockSourceGuardTotal.atAperture g.aperture hk
    (g.live.symm ▸ wellF)
  have ck := selectedCheck g checked (requestHeight g)
  cases fee with
  | «variable» key i => exact variableBody g served ck wellF
  | finiteNatKit =>
    let p := annotateTree k F (g.owner.source.path ++ g.aperture.source.relativeGuardPath) T ck
    exact ⟨⟨.finiteNatKit,T,served,p.val,p.property,True.intro⟩⟩

#print axioms selectedBody
end StockLazyUnifiedGuardPublish
