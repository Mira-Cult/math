import ParameterFreeReadersRank.CutRank
import ParameterFreeReadersCoding.PositiveCutReader
import ParameterFreeReadersRank.VeblenWitness.ActualQueryTree
import ParameterFreeReadersRank.VeblenWitness.TreeRank

namespace ParameterFreeReaders.Buchholz
open Aperture ParameterFreeReaders.VeblenWitness
open Aperture.Tree (ordinalRank ordinalRankLeaf ordinalRankNode)
open Ordinal
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

/-- Canonical next-reply tree of the actual comparison relation. A
bad comparison is a terminal child, rather than a removed move. -/
def comparisonTree (r : Nat→Nat→Prop) [DecidableRel r] (x : Nat) (h : Acc r x) : Tree Nat :=
  Acc.rec (motive:=fun _ _=>Tree Nat) (fun x _ ih=>.node (fun y=>if e:r y x then ih y e else .leaf)) h

theorem comparisonTreeUnfold (r : Nat→Nat→Prop) [DecidableRel r] (x : Nat) (h : Acc r x) :
    comparisonTree r x h=.node (fun y=>if e:r y x then comparisonTree r y (h.inv e) else .leaf) := by
  cases h
  rfl

def comparisonRoot (r : Nat→Nat→Prop) [DecidableRel r] (wf : WellFounded r) : Tree Nat :=
  .node (fun x=>comparisonTree r x (wf.apply x))

theorem comparisonTreeRank (r : Nat→Nat→Prop) [DecidableRel r] [IsWellOrder Nat r]
    (x : Nat) (h : Acc r x) : ordinalRank (comparisonTree r x h)=1+Ordinal.typein r x := by
  induction h with
  | intro x hx ih=>
    rw [comparisonTreeUnfold,ordinalRankNode]
    let f : Nat→Tree Nat := fun y=> if e:r y x then comparisonTree r y (hx y e) else .leaf
    change (⨆ y,ordinalRank (f y)+1)=1+Ordinal.typein r x
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro y
      have cut := (OrdinalAnalysisMathlib.ReadingRanks.posPlusCut r x (1+Ordinal.typein r x)).mp le_rfl
      by_cases e:r y x
      · simpa [f,e,ih y e,Order.succ_eq_add_one] using cut.2 y e
      · simpa [f,e,ordinalRankLeaf,Order.succ_eq_add_one] using cut.1
    · apply (OrdinalAnalysisMathlib.ReadingRanks.posPlusCut r x _).mpr
      constructor
      · have hn : ¬r x x := _root_.irrefl x
        have hself := Ordinal.le_iSup (fun y=>ordinalRank (f y)+1) x
        simpa [f,hn,ordinalRankLeaf,Order.succ_eq_add_one] using hself
      · intro y hy
        have h := Ordinal.le_iSup (fun y=>ordinalRank (f y)+1) y
        simpa [f,hy,ih y hy,Order.succ_eq_add_one] using h

theorem comparisonRootRank (r : Nat→Nat→Prop) [DecidableRel r] [IsWellOrder Nat r]
    (h : omega0≤Ordinal.type r) : ordinalRank (comparisonRoot r IsWellOrder.wf)=Ordinal.type r := by
  rw [comparisonRoot,ordinalRankNode]
  simp only [comparisonTreeRank]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro x
    simpa [Order.succ_eq_add_one] using
      (OrdinalAnalysisMathlib.ReadingRanks.launchCut r h _).mp le_rfl x
  · apply (OrdinalAnalysisMathlib.ReadingRanks.launchCut r h _).mpr
    intro x
    simpa [Order.succ_eq_add_one] using Ordinal.le_iSup (fun x=>1+Ordinal.typein r x+1) x

/-- The canonical comparison tree consumes exactly the remaining
replies through the first failed comparison of the current stream. -/
theorem comparisonTreeEnd (r : Nat→Nat→Prop) [DecidableRel r]
    (g : Nat→Nat) (i : Nat) (bad : ¬r (g (i+1)) (g i))
    (good : ∀ j < i, r (g (j+1)) (g j))
    (x : Nat) (h : Acc r x) :
    ∀ q : Nat, 0 < q → q ≤ i+1 → x=g (q-1) →
      treeEnd (comparisonTree r x h) g q=i+2 := by
  induction h with
  | intro x hx ih =>
    intro q hq hqi he
    rw [comparisonTreeUnfold]
    change treeEnd (if e:r (g q) x then comparisonTree r (g q) (hx (g q) e) else .leaf) g (q+1)=i+2
    by_cases e:q=i+1
    · subst q
      have hn : ¬r (g (i+1)) x := by simpa [he] using bad
      rw [dite_eq_right hn]
      rfl
    · have hp : r (g q) x := by
        rw [he,show q=(q-1)+1 by omega]
        exact good (q-1) (by omega)
      rw [dite_eq_left hp]
      exact ih _ hp _ (by omega) (by omega) (by simp)

theorem comparisonRootEnd (r : Nat→Nat→Prop) [DecidableRel r] (wf : WellFounded r)
    (g : Nat→Nat) (i : Nat) (bad : ¬r (g (i+1)) (g i))
    (good : ∀ j < i, r (g (j+1)) (g j)) :
    treeEnd (comparisonRoot r wf) g 0=i+2 := by
  exact comparisonTreeEnd r g i bad good (g 0) (wf.apply (g 0)) 1 (by omega) (by omega) rfl

/-- Exact tree-level bridge for any original actual terminating
source reader satisfying the accepted chronological first-failure
specification. In particular, no query-rank premise is assumed. -/
theorem actualComparisonRoot {p : Aperture.Bridge.PR 2} {op : Op} {t : ParameterFreeReaders.Term}
    (h : Acc (Step op) (.eval t [] .done))
    (wf : WellFounded (fun x y=>Aperture.Bridge.test p x y=1))
    (total : ∀ g, ∃ i r, CPS.FirstFailure p g i r ∧ Stream.Eval op g t [] 0 (.num i) r) :
    actualQueryTree op h=comparisonRoot (fun x y=>Aperture.Bridge.test p x y=1) wf := by
  apply queryTreeExt
  intro g
  obtain ⟨i,r,⟨hr,hbad,hgood⟩,he⟩:=total g
  have ha:=VeblenWitness.Trace.queryTreeEnd (Stream.evalTrace he .done) h
  rw [queryTreeDone] at ha
  have hc := comparisonRootEnd (fun x y=>Aperture.Bridge.test p x y=1) wf g i hbad hgood
  rw [treeEndCount] at ha hc
  simpa [hr] using ha.trans (hr.trans hc.symm)

theorem positiveActualComparisonRank (m k : Nat) (hm : 0<m) (hk : 0<k) :
    let := presentationWellOrder m k hm hk
    ordinalRank (actualQueryTree (positiveReaderOp m k)
      (closedReader_accessible (positiveReaderLevel m k hm).typed (positiveReaderOp m k))) =
      Ordinal.type (presentationRelation m k) := by
  let := presentationWellOrder m k hm hk
  rw [actualComparisonRoot (p:=presentationPR m k)
    _ (presentationWF m k hm hk) (positiveReaderCorrect m k hm hk)]
  exact comparisonRootRank (presentationRelation m k) (presentationInfinite m k hm hk)

theorem cutActualComparisonRank {m k : Nat} (d : CutTIProgram m k) (hm : 0<m) (hk : 0<k) :
    let := presentationWellOrder m k hm hk
    ordinalRank (actualQueryTree (cutReaderOp m k)
      (closedReader_accessible d.readerLevel.typed (cutReaderOp m k))) =
      Ordinal.type (presentationRelation m k) := by
  let := presentationWellOrder m k hm hk
  have he := actualComparisonRoot (p:=presentationPR m k) (op:=cutReaderOp m k) (t:=d.reader)
    (closedReader_accessible d.readerLevel.typed (cutReaderOp m k)) (presentationWF m k hm hk) d.readerCorrect
  rw [he]
  exact comparisonRootRank (presentationRelation m k) (presentationInfinite m k hm hk)

#print axioms comparisonTreeRank
#print axioms comparisonRootRank
#print axioms actualComparisonRoot
#print axioms positiveActualComparisonRank
#print axioms cutActualComparisonRank
end ParameterFreeReaders.Buchholz
