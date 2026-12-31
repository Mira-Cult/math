import NativeExactGradeCalibration
import NativeSelectedSemantics
import AddressedTypeTranslation
import NativeTypedBuilders

/-! Same-grade cofinal-evaluator obstruction for actual typed query
terms. An initial ask is a term constructor, not an abstract closure
hypothesis. No decidability of the notation domain is used. -/
namespace NativeLongAsk.HistoricalQuietGraph
open NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk.FinitePlan.Numeric.HistoricalCodec
open NativeQuery.NativeSelectedSemantics NativeQuery.NativeTypedBuilders
open NativeQuery.AddressedTypeTranslation
open NativeLazyReceipt NativeConcreteOrdinal NativeCalibration Ordinal
noncomputable section

theorem scopedRen (t : Term) {d e D : Nat} (h : tmScoped d e t)
    (r : Nat→Nat) (hr : ∀ i<d,r i<D) : tmScoped D e (t.ren r) := by
  induction t generalizing d e D r with
  | var i => exact hr i h
  | lam a b ih =>
    exact ⟨h.1,ih h.2 _ (by
      intro i hi
      cases i with
      | zero => simp [upRen]
      | succ i => exact Nat.succ_lt_succ (hr _ (Nat.lt_of_succ_lt_succ hi)))⟩
  | app a b iha ihb => exact ⟨iha h.1 _ hr,ihb h.2 _ hr⟩
  | gen k b ih => exact ih h _ hr
  | spec f a ih => exact ⟨ih h.1 _ hr,h.2⟩
  | ask f ih => exact ih h _ hr

def evaluatorTerm (E R : Term) : Term :=
  .ask (.lam CN (.app (R.ren (·+1)) (.app (E.ren (·+1)) (.var 0))))

theorem evaluatorTyped {k : Nat} (hk : 2≤k) {E R : Term} {a b : Ty}
    (hE : RawTypedFwd k (fun _=>0) [] E (.arr CN a))
    (hR : RawTypedFwd k (fun _=>0) [] R (.arr a b)) :
    RawTypedFwd k (fun _=>0) [] (evaluatorTerm E R) b := by
  apply RawTypedFwd.ask
  apply RawTypedFwd.lam
  · simpa only [Nat.sub_add_cancel hk] using cnKind (k-2) (fun _=>0)
  · exact .app (renameTyped hR [CN] _ (by simp [Renames]))
      (.app (renameTyped hE [CN] _ (by simp [Renames])) (.var rfl))

theorem evaluatorScoped {E R : Term} (hE : tmScoped 0 0 E) (hR : tmScoped 0 0 R) :
    tmScoped 0 0 (evaluatorTerm E R) := by
  change tyScoped 0 CN ∧ tmScoped 1 0 (R.ren (·+1)) ∧
    tmScoped 1 0 (E.ren (·+1)) ∧ 0<1
  exact ⟨by simp [CN,tyScoped],scopedRen R hR _ (by omega),scopedRen E hE _ (by omega),by decide⟩

theorem evaluatorQuiet (E R : Term) : NoSilent (evaluatorTerm E R) := by
  rintro ⟨u,h⟩
  unfold evaluatorTerm at h
  cases h with
  | ask h => cases h

theorem evaluatorMacro {E R : Term} {n : Nat} {u : Term}
    (h : Silent (.app R (.app E (numeral n))) u) :
    NativeLongAsk.QuietGraph.MacroAt n (evaluatorTerm E R) u := by
  refine ⟨_,Selected.reply n (.lam _ _),?_⟩
  have hβ := Selected.beta (a:=CN)
    (b:=.app (R.ren (·+1)) (.app (E.ren (·+1)) (.var 0))) (canonicalNumValue n).1
  have e : (Term.app (R.ren (·+1)) (.app (E.ren (·+1)) (.var 0))).plug (numeral n)
      = .app R (.app E (numeral n)) := by
    change Term.app ((R.ren (·+1)).plug _) (.app ((E.ren (·+1)).plug _) (numeral n)) = _
    rw [plugLift,plugLift]
  rw [e] at hβ
  exact .step hβ h

/-- Proposition 9.3, with the actual source grammar and its
exact same-grade ceiling. The hypothesis says that the fixed reader
on each numerical evaluation result has the indicated rank.
It does not assume any closure under a universal reader. -/
theorem nativeCofinalEvaluatorImpossiblePlus {k : Nat} (hk : 2≤k)
    {E R : Term} {a b : Ty}
    (hE : RawTypedFwd k (fun _=>0) [] E (.arr CN a)) (sE : tmScoped 0 0 E)
    (hR : RawTypedFwd k (fun _=>0) [] R (.arr a b)) (sR : tmScoped 0 0 R)
    (valid : Nat→Prop) (value : Nat→Ordinal.{0})
    (run : ∀ n,valid n→∃ q : State,
      Silent (.app R (.app E (numeral n))) q.val ∧ value n≤sourceOrdinalRank source q) :
    (⨆ n : {n // valid n},value n.val+1)<gradeNorm k := by
  have ht := evaluatorTyped hk hE hR
  have hs := evaluatorScoped sE sR
  let q : State := ⟨evaluatorTerm E R,NativeQuery.NativeSourceReceiptExact.typedAcc hk _ _ ht hs,evaluatorQuiet E R⟩
  have hq : GradeRoot k q := ⟨_,_,ht,hs,LiteralSourceTrace.nil _⟩
  apply lt_of_le_of_lt _ (lt_of_le_of_lt (sourceLeRoot source q) (gradeRootNormStrict hk q hq))
  apply Ordinal.iSup_le
  intro n
  obtain ⟨p,h,hle⟩:=run n.val n.property
  have edge : source.edge p q := ⟨n.val,evaluatorMacro h⟩
  exact le_trans (add_le_add hle (le_refl _)) (edgeRankSuccLe source edge)

/-- The code-value supremum itself is strictly below the ceiling. -/
theorem nativeCofinalEvaluatorImpossible {k : Nat} (hk : 2≤k)
    {E R : Term} {a b : Ty}
    (hE : RawTypedFwd k (fun _=>0) [] E (.arr CN a)) (sE : tmScoped 0 0 E)
    (hR : RawTypedFwd k (fun _=>0) [] R (.arr a b)) (sR : tmScoped 0 0 R)
    (valid : Nat→Prop) (value : Nat→Ordinal.{0})
    (run : ∀ n,valid n→∃ q : State,
      Silent (.app R (.app E (numeral n))) q.val ∧ value n≤sourceOrdinalRank source q) :
    (⨆ n : {n // valid n},value n.val)<gradeNorm k := by
  apply lt_of_le_of_lt _ (nativeCofinalEvaluatorImpossiblePlus hk hE sE hR sR valid value run)
  exact Ordinal.iSup_le (fun n=>le_trans (le_of_lt (lt_add_one _)) (Ordinal.le_iSup _ n))

/-- In particular the evaluator may compute an object silently and
hand that object to the fixed reader value. -/
theorem pureCofinalEvaluatorImpossible {k : Nat} (hk : 2≤k)
    {E R : Term} {a b : Ty}
    (hE : RawTypedFwd k (fun _=>0) [] E (.arr CN a)) (sE : tmScoped 0 0 E)
    (hR : RawTypedFwd k (fun _=>0) [] R (.arr a b)) (sR : tmScoped 0 0 R)
    (rV : Value R) (valid : Nat→Prop) (value : Nat→Ordinal.{0})
    (run : ∀ n, valid n→∃ v : Term, Value v ∧ Silent (.app E (numeral n)) v ∧
      ∃ q : State, Silent (.app R v) q.val ∧ value n≤sourceOrdinalRank source q) :
    (⨆ n : {n // valid n},value n.val)<gradeNorm k :=
  nativeCofinalEvaluatorImpossible hk hE sE hR sR valid value fun n hn=>by
    obtain ⟨v,_,h,q,hq,hle⟩:=run n hn
    exact ⟨q,silentTrans (silentAppR h rV) hq,hle⟩

#print axioms evaluatorTyped
#print axioms evaluatorScoped
#print axioms evaluatorMacro
#print axioms nativeCofinalEvaluatorImpossiblePlus
#print axioms nativeCofinalEvaluatorImpossible
#print axioms pureCofinalEvaluatorImpossible
end
end NativeLongAsk.HistoricalQuietGraph
