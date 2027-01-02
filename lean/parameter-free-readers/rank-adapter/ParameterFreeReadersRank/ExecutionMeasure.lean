import ParameterFreeReadersRank.VeblenWitness.ActualQueryTree
import ParameterFreeReadersRank.VeblenWitness.TreeRank
import ParameterFreeReadersRank.FullHistoryRank
namespace ParameterFreeReaders
open Aperture Aperture.Tree Ordinal _root_.ParameterFreeReaders.Stream VeblenWitness Order
open scoped Ordinal
set_option autoImplicit false
noncomputable section

/-- An ordinal bound on the actual full microstep tree. Private work
charges a genuine successor, and a draw uses the query rank as budget. -/
def executionMeasure (op : Op) {c : Config} (h : Acc (Step op) c) : Ordinal :=
  Acc.rec (motive := fun _ _=>Ordinal) (fun c hc ih =>
    if isDraw c then ω*ordinalRank (actualQueryTree op (.intro c hc))
    else
      match hp : privateNext op c with
      | none=>0
      | some d=>ih d (privateStepOfNext hp)+1) h

theorem executionMeasureUnfold (op : Op) {c : Config} (h : Acc (Step op) c) :
    executionMeasure op h =
      if isDraw c then ω*ordinalRank (actualQueryTree op h)
      else match hp : privateNext op c with
      | none=>0
      | some _=> executionMeasure op (h.inv (privateStepOfNext hp))+1 := by
  cases h
  rfl

theorem executionMeasureBudget (op : Op) {c : Config} (h : Acc (Step op) c) :
    executionMeasure op h<ω*(ordinalRank (actualQueryTree op h)+1) := by
  induction h with
  | intro c hc ih =>
    rw [executionMeasureUnfold]
    cases hd : isDraw c with
    | true =>
      simp only [ite_true]
      exact mul_lt_mul_of_pos_left (lt_add_one _) omega0_pos
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      split
      · apply mul_pos omega0_pos
        exact add_pos_of_right zero_lt_one _
      · rename_i d hp
        have hq:=queryTreePrivate op (Acc.intro c hc) hd hp
        rw [hq]
        have hb:=ih d (privateStepOfNext hp)
        have hl : IsSuccLimit (ω*(ordinalRank (actualQueryTree op ((Acc.intro c hc).inv (privateStepOfNext hp)))+1)) := by
          rw [mul_add,mul_one]
          exact isSuccLimit_add _ isSuccLimit_omega0
        exact (by simpa only [Order.succ_eq_add_one] using hl.succ_lt hb)

theorem executionMeasureStrict {op : Op} {c d : Config} (h : Acc (Step op) c)
    (hs : Step op d c) :
    executionMeasure op (h.inv hs)<executionMeasure op h := by
  rw [executionMeasureUnfold op h]
  cases hs with
  | @draw n e k =>
    simp only [isDraw,ite_true]
    have hq:=queryTreeDraw op h rfl
    rw [hq,ordinalRankNode]
    have hx:=Ordinal.le_iSup (fun n=>ordinalRank (actualQueryTree op (h.inv (repliedStep op (.eval .draw e k) n rfl)))+1) n
    exact (executionMeasureBudget op (h.inv Step.draw)).trans_le (mul_le_mul_right hx _)
  | var hlook =>
    simp only [isDraw,Bool.false_eq_true,ite_false,privateNext]
    split
    · rename_i he
      simp [hlook] at he
    · rename_i w he
      simp [hlook] at he
      subst w
      exact lt_add_one _
  | _ => simp [isDraw,privateNext]

theorem runAccessible {op : Op} {c d : Config} (h : Acc (Step op) c) {xs : List Nat}
    (hr : run op c xs=some d) : Acc (Step op) d := by
  induction xs generalizing c with
  | nil =>
    simp [run] at hr
    subst d
    exact h
  | cons a xs ih =>
    cases hn : next op c a with
    | none => simp [run,hn] at hr
    | some e =>
      apply ih (h.inv (next_iff.mp hn).1)
      simpa [run,hn] using hr

noncomputable def historyMeasure (op : Op) {t A : _} (h : Typed [] t A)
    (v : LegalHistory op t) : Ordinal :=
  let hr := Classical.choose_spec ((run_legal op _ v.val).mpr v.property)
  executionMeasure op (runAccessible (closedReader_accessible h op) hr)

theorem runAppend (op : Op) (c : Config) (xs ys : List Nat) :
    run op c (xs++ys)=(run op c xs).bind (fun d=>run op d ys) := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    cases hn : next op c a <;> simp [run,hn,ih]

theorem historyMeasureRead {op : Op} {t A} (h : Typed [] t A) (v : LegalHistory op t)
    {c : Config} (hr : run op (.eval t [] .done) v.val=some c) :
    historyMeasure op h v=executionMeasure op (runAccessible (closedReader_accessible h op) hr) := by
  unfold historyMeasure
  have he:=Classical.choose_spec ((run_legal op _ v.val).mpr v.property)
  rw [he] at hr
  cases hr
  rfl

theorem historyMeasureStrict {op : Op} {t A} (h : Typed [] t A) {u v : LegalHistory op t}
    (hs : fullStep op t u v) : historyMeasure op h u<historyMeasure op h v := by
  obtain ⟨a,ha⟩:=hs
  obtain ⟨c,hc⟩:=(run_legal op _ v.val).mpr v.property
  obtain ⟨d,hd⟩:=(run_legal op _ u.val).mpr u.property
  have hn : next op c a=some d := by
    rw [ha,runAppend,hc] at hd
    simpa [run] using hd
  rw [historyMeasureRead h u hd,historyMeasureRead h v hc]
  exact executionMeasureStrict _ (next_iff.mp hn).1

theorem fullRankMeasure {t A} (h : Typed [] t A) (op : Op) :
    fullRootRank h op≤executionMeasure op (closedReader_accessible h op) := by
  let := fullStepWF h op
  have hr:=rankBoundBy (fullStep op t) (historyMeasure op h)
    (fun _ _ hs=>historyMeasureStrict h hs) (fullRoot op t)
  change fullRootRank h op≤_ at hr
  rw [historyMeasureRead h _ (by rfl : run op (.eval t [] .done) []=some (.eval t [] .done))] at hr
  exact hr

#print axioms executionMeasureStrict
#print axioms fullRankMeasure
end
end ParameterFreeReaders
