import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardPublishedQueryTree
import TreeOrdinalInterpretation
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree
open NativeQuery.TreeOrdinalInterpretation Ordinal
open Aperture.Tree

theorem runAppend (op : ParameterFreeReaders.Op) (c : Config) (xs ys : List Nat) :
    run op c (xs++ys)=(run op c xs).bind (fun d=>run op d ys) := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.cons_append,run]
    cases hn : ParameterFreeReaders.next op c a <;> simp [ih]

theorem runLegalWitness {op t c} {w : List Nat} (h : run op (.eval t [] .done) w=some c) :
    History.Legal (LabelStep op) (.eval t [] .done) w :=
  (run_legal op _ _).mp ⟨c,h⟩

/-- Every actual query tree is bounded by any strict ordinal labeling
of its genuine full history order, even when the current branch has
passed through silent transitions. This uses the literal step
comparator, not the definition of a new rank by proof height. -/
theorem readerTreeRankBound {op : ParameterFreeReaders.Op} {t : Term}
    (F : LegalHistory op t → Ordinal.{0})
    (strict : ∀ u v : LegalHistory op t, (∃ a,u.val=v.val++[a])→F u<F v)
    {c : Config} (h : Acc (Step op) c) (w : List Nat)
    (hw : run op (.eval t [] .done) w=some c) :
    rank (readerTree op c h).erase ≤ F ⟨w,runLegalWitness hw⟩ := by
  induction h generalizing w with
  | intro c hh ih =>
    cases e : head op c with
    | done v =>
      have he:=headDone op c v e
      subst c
      rw [readerTreeDone]
      exact bot_le
    | draw es k =>
      have he:=headDraw op c es k e
      subst c
      rw [readerTreeDraw]
      change (⨆ n,rank (readerTree op (.ret (.num n) k) _).erase+1)≤_
      apply Ordinal.iSup_le
      intro a
      have hw' : run op (.eval t [] .done) (w++[a])=some (.ret (.num a) k) := by
        rw [runAppend,hw]
        rfl
      have hle := ih _ (.draw (n:=a)) (w++[a]) hw'
      exact Order.succ_le_of_lt (hle.trans_lt (strict _ _ ⟨a,rfl⟩))
    | next c' =>
      obtain ⟨_,hn,hp⟩:=headNextInfo op c c' e
      rw [readerTreeNext _ e]
      have hw' : run op (.eval t [] .done) (w++[0])=some c' := by
        rw [runAppend,hw]
        change run op c [0]=some c'
        simp [run,label_computes (private_label hp)]
      exact (ih _ (headNext op c c' e) (w++[0]) hw').trans (le_of_lt (strict _ _ ⟨0,rfl⟩))
    | stuck =>
      rw [readerTreeStuck _ e]
      exact bot_le

theorem actualBoardRankBound (m d : Nat) (op : ParameterFreeReaders.Op)
    (F : LegalHistory op (boardReaderDir m d).term→Ordinal.{0})
    (strict : ∀ u v : LegalHistory op (boardReaderDir m d).term,
      (∃ a,u.val=v.val++[a])→F u<F v) :
    rank (branch (fun _=>true) (start : Position) (accessible (boardStops m d))) ≤ F ⟨[],trivial⟩ := by
  have h := actualBoardTreeUpper m d op (accessible (boardStops m d))
  exact (mono h).trans (readerTreeRankBound F strict _ [] rfl)

#print axioms actualBoardRankBound
end Aperture.Graded.Port.DirectReader
