import ArrowFloorOrdinal

/-! The exact physical/prompts and numerical history suprema. The sole
external input of the upper transfer is a bound on the actual numerical
history types, not an assumed bound on the physical execution trees. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.Graded.ArrowFloor
open NativeQuery.TreeOrdinalInterpretation Aperture.Tree Ordinal
open scoped Ordinal
noncomputable section

theorem keepBound {d : Nat} (s : State Nat Nat) (h : Acc (Edge (arrowClock d)) s) :
    branch prompt s h ≼ branch (fun _=>true) s h:=by
  induction h with
  | intro s next ih=>
    cases s with
    | blocked=>trivial
    | run x k=>
      cases k with
      | nil=>trivial
      | cons op k=>
        rw [unfoldBranch,unfoldBranch]
        let f:=fun a=>branch prompt (step (arrowClock d) x k a op) (next _ (.move ..))
        let g:=fun a=>branch (fun _=>true) (step (arrowClock d) x k a op) (next _ (.move ..))
        change (if prompt op then .node f else f 0)≼.node g
        split
        · exact fun a=>⟨a,ih _ (.move ..)⟩
        · exact Tree.trans (ih _ (.move ..)) (Tree.child g 0)

theorem capBound (d : Nat)(full : Bool):cap d full≼cap d true:=by
  cases full
  · exact keepBound _ _
  · exact Tree.refl _

theorem physicalHistoryBound (d : Nat)(full : Bool):rank (cap d full)≤Ordinal.type (historyOrder d).lt:=by
  apply le_trans (mono (capBound d full))
  have sub := Aperture.Descent.compareRanks (historyOrder d)
    (Aperture.Bridge.labelBound (Aperture.KB.labels (cap d true)))
    (Aperture.Descent.checkCovers (historyOrder d) (Aperture.KB.label []))
  have b := mono (Tree.trans sub (child _ _))
  change rank (cap d true) ≤ rank (Aperture.Descent.descent (historyOrder d)) at b
  rw [descentRank] at b
  exact b

theorem calibratedFromHistory (h:∀ d,Ordinal.type (historyOrder d).lt≤ε₀):
    (⨆ d : Nat,Ordinal.type (historyOrder d).lt)=ε₀ ∧
    ∀ full, (⨆ d : Nat,rank (cap d full))=ε₀ :=by
  refine ⟨le_antisymm (Ordinal.iSup_le h) historyFloorLower,?_⟩
  intro full
  exact le_antisymm (Ordinal.iSup_le (fun d=>le_trans (physicalHistoryBound d full) (h d)))
    (physicalFloorLower full)

#print axioms physicalHistoryBound
#print axioms calibratedFromHistory
end
end Aperture.Graded.ArrowFloor
