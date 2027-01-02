import OrdinalAnalysisAdaptersClosedOpeningSpectrum436.OriginalReaderHistory
import ParameterFreeReadersRank.AnalyticUpper
namespace ParameterFreeReaders
open Aperture Aperture.Tree Ordinal _root_.ParameterFreeReaders.Stream VeblenWitness
open Aperture.Bridge Aperture.Pure.LazyCPS Buchholz PhysicalPlacement
open Aperture.KB.OrdinalUpper NativeQuery.TreeOrdinalInterpretation
open scoped Ordinal
set_option autoImplicit false
noncomputable section

/-- The original numerical comparison, including its actual invalid-code
initial block. No change in the admitted history relation. -/
def readerOrder {t A} (h : Typed [] t A) (p : PR 3) : Aperture.Descent.Order where
  lt := Numeric.PRHistoryRelation p t
  test := fun _ _=>inferInstanceAs (Decidable (_ = 1))
  irrefl := fun n hn=>Numeric.compare_irrefl (Numeric.dispatch p) t n ((Numeric.historyPRExact p t n n).mp hn)
  trans := fun hx hy=>(Numeric.historyPRExact p t _ _).mpr
    (Numeric.compare_trans _ _ ((Numeric.historyPRExact p t _ _).mp hx) ((Numeric.historyPRExact p t _ _).mp hy))
  total := fun x y=>by
    rcases Numeric.compare_linear (Numeric.dispatch p) t x y with h|rfl|h
    · exact Or.inr (Or.inl ((Numeric.historyPRExact p t _ _).mpr h))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ((Numeric.historyPRExact p t _ _).mpr h))
  wf := Numeric.historyPRWellFounded p h

def readerHistoryLabel {t A} (h : Typed [] t A) (p : PR 3) (n : Nat) : Ordinal :=
  let u:=fullCover (Numeric.dispatch p) (closedReader_accessible h (Numeric.dispatch p))
  match Numeric.decode (Numeric.dispatch p) t n with
  | none=>n
  | some v=>ω+position u v.val

theorem readerHistoryLabelStrict {t A} (h : Typed [] t A) (p : PR 3) {x y : Nat}
    (hy : (readerOrder h p).lt x y) :
    readerHistoryLabel h p x<readerHistoryLabel h p y := by
  have hy := (Numeric.historyPRExact p t x y).mp hy
  unfold readerHistoryLabel
  cases hx : Numeric.decode (Numeric.dispatch p) t x <;>
    cases hy' : Numeric.decode (Numeric.dispatch p) t y <;>
    simp [Numeric.compare,hx,hy'] at hy ⊢
  · exact_mod_cast hy
  · exact (natCast_lt_omega0 x).trans_le le_self_add
  · rename_i x' y'
    exact positionStrict _ _ _
      (fullCoverValid (closedReader_accessible h _) x'.val x'.property)
      (fullCoverValid (closedReader_accessible h _) y'.val y'.property)
      (KB.apertureBefore ((KB.lt_iff _ _).mp hy))

theorem readerHistoryLabelBound {t A} (h : Typed [] t A) (p : PR 3) (n : Nat) :
    readerHistoryLabel h p n<
      ω+weight (fullCover (Numeric.dispatch p) (closedReader_accessible h (Numeric.dispatch p))) := by
  unfold readerHistoryLabel
  split
  · exact (natCast_lt_omega0 n).trans_le le_self_add
  · rename_i v hv
    exact add_lt_add_right (positionBound _ _ (fullCoverValid (closedReader_accessible h _) v.val v.property)) ω

/-- Every numerical code of the original reader is bounded uniformly,
including codes outside its actual full execution histories. -/
theorem sourceHistoryStrict {m : Nat} (hm : 0<m) (p : PR 3) {t : Term}
    (h : LevelTyped m [] t .nat) :
    Ordinal.type (readerOrder h.typed p).lt<finiteLevelOrdinal m := by
  let u:=fullCover (Numeric.dispatch p) (closedReader_accessible h.typed (Numeric.dispatch p))
  have hR : rank u<finiteLevelOrdinal m := by
    rw [nativeRankRead]
    exact (fullCoverRank _ _).trans_lt (sourceMeasureStrict hm p h)
  have hW : weight u<finiteLevelOrdinal m := by
    unfold weight
    have hh:=finitePrincipalAdd hm (finitePrincipalMul hm (finiteOmegaLt hm) hR)
      (one_lt_omega0.trans (finiteOmegaLt hm))
    rw [←finiteLevelEpsilon hm]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr hh
  exact (typeBound _ _ (readerHistoryLabelStrict h.typed p) _ (readerHistoryLabelBound h.typed p)).trans_lt
    (finitePrincipalAdd hm (finiteOmegaLt hm) hW)

theorem sourceQueryLeFull {t : Term} (h : Typed [] t .nat) (p : PR 3) :
    ordinalRank (actualQueryTree (PRSource.literalOp p)
      (closedReader_accessible h (PRSource.literalOp p)))≤fullRootRank h (PRSource.literalOp p) := by
  let w:=fullStepWF h (PRSource.literalOp p)
  let F : LegalHistory (PRSource.literalOp p) t→Ordinal := @WellFounded.rank _ (fullStep (PRSource.literalOp p) t) w
  have hs : ∀ (u v : LegalHistory (PRSource.literalOp p) t), (∃ a,u.val=v.val++[a])→F u<F v := by
    intro u v hu
    let := w
    exact WellFounded.rank_lt_of_rel (show fullStep (PRSource.literalOp p) t u v from hu)
  have hr:=Aperture.Graded.Port.DirectReader.readerTreeRankBound F hs (closedReader_accessible h (PRSource.literalOp p)) [] rfl
  rw [Aperture.Graded.Port.DirectReader.readerTreeExact,nativeRankRead] at hr
  exact hr

namespace PhysicalPlacement.LevelReader
def fullRank {m : Nat} (r : LevelReader m) : Ordinal :=
  fullRootRank r.level.typed (Numeric.dispatch r.dispatch)
def historyType {m : Nat} (r : LevelReader m) : Ordinal :=
  Ordinal.type (readerOrder r.level.typed r.dispatch).lt

theorem queryLeFull {m : Nat} (r : LevelReader m) : r.queryRank≤r.fullRank :=
  sourceQueryLeFull r.level.typed r.dispatch

theorem fullLtHistory {m : Nat} (r : LevelReader m) : r.fullRank<r.historyType := by
  let := historyKBWellOrder r.level.typed (Numeric.dispatch r.dispatch)
  let := r.level.typed.analyticCompilation
  let := Numeric.positivePRHistoryWO r.dispatch r.level.typed.analyticCompilation.acyclic r.level.typed.analyticCompilation.positive
  exact (fullRankBelowKB r.level.typed _).trans_le (r.level.typed.analyticLegalHistoryLePR r.dispatch)
end PhysicalPlacement.LevelReader

theorem sourceFullExact (m : Nat) (hm : 0<m) :
    (⨆ r : LevelReader m,r.fullRank)=finiteLevelOrdinal m := by
  apply le_antisymm
  · exact Ordinal.iSup_le (fun r=>(sourceFullStrict hm r.dispatch r.level).le)
  · rw [←sourceQueryExact m hm]
    exact Ordinal.iSup_le (fun r=>r.queryLeFull.trans (Ordinal.le_iSup _ r))

theorem sourceHistoryExact (m : Nat) (hm : 0<m) :
    (⨆ r : LevelReader m,r.historyType)=finiteLevelOrdinal m := by
  apply le_antisymm
  · exact Ordinal.iSup_le (fun r=>(sourceHistoryStrict hm r.dispatch r.level).le)
  · rw [←sourceFullExact m hm]
    exact Ordinal.iSup_le (fun r=>r.fullLtHistory.le.trans (Ordinal.le_iSup _ r))

#print axioms sourceHistoryStrict
#print axioms sourceQueryLeFull
#print axioms sourceFullExact
#print axioms sourceHistoryExact
end
end ParameterFreeReaders
