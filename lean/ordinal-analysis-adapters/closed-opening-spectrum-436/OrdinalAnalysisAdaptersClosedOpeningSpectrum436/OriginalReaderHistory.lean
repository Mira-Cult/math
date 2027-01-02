import ParameterFreeReadersRank.ExecutionMeasure
import OrdinalAnalysisAdaptersClosedOpeningSpectrum436.OriginalReaderQuery
import KBRankUpper
import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardReaderOrdinal
namespace ParameterFreeReaders
open Aperture Aperture.Tree Ordinal _root_.ParameterFreeReaders.Stream VeblenWitness
open scoped Ordinal
set_option autoImplicit false
noncomputable section

/-- A total successor tree for bounding the legal histories: private
steps are copied at all digits, while actual legal private labels
remain zero. The copy does not alter the rank recurrence. -/
def fullCover (op : Op) {c : Config} (h : Acc (Step op) c) : Tree Nat :=
  Acc.rec (motive:=fun _ _=>Tree Nat) (fun c _ ih =>
    if hd : isDraw c=true then .node (fun n=>ih (replied c n) (repliedStep op c n hd))
    else match hp : privateNext op c with
    | none=>.leaf
    | some d=>.node (fun _=>ih d (privateStepOfNext hp))) h

theorem fullCoverUnfold (op : Op) {c : Config} (h : Acc (Step op) c) :
    fullCover op h = if hd : isDraw c=true then
      .node (fun n=>fullCover op (h.inv (repliedStep op c n hd)))
    else match hp : privateNext op c with
    | none=>.leaf
    | some _=>.node (fun _=>fullCover op (h.inv (privateStepOfNext hp))) := by
  cases h
  rfl

theorem fullCoverRank (op : Op) {c : Config} (h : Acc (Step op) c) :
    ordinalRank (fullCover op h)≤executionMeasure op h := by
  induction h with
  | intro c hc ih =>
    rw [fullCoverUnfold]
    split
    · rename_i hd
      rw [ordinalRankNode,Ordinal.iSup_le_iff]
      intro n
      have hs:=Order.succ_le_iff.mpr (executionMeasureStrict (Acc.intro c hc) (repliedStep op c n hd))
      exact (add_le_add_left (ih _ (repliedStep op c n hd)) 1).trans
        (by simpa only [Order.succ_eq_add_one] using hs)
    · split
      · rw [ordinalRankLeaf]
        exact zero_le
      · rename_i d hp
        rw [ordinalRankNode,Ordinal.iSup_le_iff]
        intro n
        have hs:=Order.succ_le_iff.mpr (executionMeasureStrict (Acc.intro c hc) (privateStepOfNext hp))
        exact (add_le_add_left (ih _ (privateStepOfNext hp)) 1).trans
          (by simpa only [Order.succ_eq_add_one] using hs)

theorem fullCoverValid {op : Op} {c : Config} (h : Acc (Step op) c)
    (xs : List Nat) (hv : History.Legal (LabelStep op) c xs) :
    Aperture.KB.valid (fullCover op h) xs=true := by
  induction xs generalizing c with
  | nil => cases fullCover op h <;> rfl
  | cons a xs ih =>
    obtain ⟨d,hd,hv⟩:=hv
    have he:=next_iff.mpr hd
    rw [fullCoverUnfold]
    split
    · rename_i hd'
      rw [nextDraw op c a hd'] at he
      cases he
      exact ih (h.inv hd.1) hv
    · rename_i hnd
      have hn : isDraw c=false := Bool.eq_false_iff.mpr hnd
      have ha : a=0 := by
        obtain ⟨hs,hl⟩:=hd
        cases hs <;> simp_all [isDraw]
      subst a
      rw [nextPrivate op c hn] at he
      split
      · rename_i hp
        rw [hp] at he
        contradiction
      · rename_i d' hp
        rw [hp] at he
        cases he
        exact ih (h.inv hd.1) hv

theorem KB.apertureBefore {xs ys : List Nat} (h : KB xs ys) :
    Aperture.KB.before xs ys=true := by
  induction h with
  | extendRoot => rfl
  | smaller h=>simp [Aperture.KB.before,h]
  | same h ih=>simp [Aperture.KB.before,ih]

theorem finitePrincipalAdd {m : Nat} (hm : 0<m) :
    IsPrincipal (·+·) (Buchholz.finiteLevelOrdinal m) := by
  rw [←Buchholz.finiteLevelEpsilon hm]
  exact isPrincipal_add_omega0_opow _

theorem finitePrincipalMul {m : Nat} (hm : 0<m) :
    IsPrincipal (·*·) (Buchholz.finiteLevelOrdinal m) := by
  have eq : ω^ω^(Buchholz.finiteLevelOrdinal m)=Buchholz.finiteLevelOrdinal m := by
    rw [Buchholz.finiteLevelEpsilon hm,Buchholz.finiteLevelEpsilon hm]
  exact eq ▸ isPrincipal_mul_omega0_opow_opow _

theorem finiteOmegaLt {m : Nat} (hm : 0<m) :
    ω<Buchholz.finiteLevelOrdinal m :=
  (omega0_lt_epsilon 0).trans_le (Buchholz.epsilonZeroLeFiniteLevel hm)

open Aperture.Bridge Aperture.Pure.LazyCPS PhysicalPlacement in
theorem sourceMeasureStrict {m : Nat} (hm : 0<m) (p : PR 3)
    {t : Term} (h : LevelTyped m [] t .nat) :
    executionMeasure (PRSource.literalOp p) (closedReader_accessible h.typed (PRSource.literalOp p))
      <Buchholz.finiteLevelOrdinal m := by
  have hq:=sourceQueryStrict hm p h
  have one : 1<Buchholz.finiteLevelOrdinal m:=one_lt_omega0.trans (finiteOmegaLt hm)
  exact (executionMeasureBudget _ _).trans
    (finitePrincipalMul hm (finiteOmegaLt hm) (finitePrincipalAdd hm hq one))

open Aperture.Bridge Aperture.Pure.LazyCPS PhysicalPlacement in
theorem sourceFullStrict {m : Nat} (hm : 0<m) (p : PR 3)
    {t : Term} (h : LevelTyped m [] t .nat) :
    fullRootRank h.typed (PRSource.literalOp p)<Buchholz.finiteLevelOrdinal m :=
  (fullRankMeasure h.typed _).trans_lt (sourceMeasureStrict hm p h)

#print axioms fullCoverRank
#print axioms fullCoverValid
#print axioms sourceFullStrict
end
end ParameterFreeReaders
