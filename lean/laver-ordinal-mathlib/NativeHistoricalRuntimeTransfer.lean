import NativeHistoricalTypedUpper
import NativeChronologicalRuntime
import NativeTerminalTrace
import NativeCompiledReaderClosed

namespace NativeLongAsk.HistoricalQuietGraph
open NativeLongAsk NativeLazyReceipt
open NativeLazyReceipt.Semantic
open NativeCalibration
open NativeQuery.NativeStreamTrace NativeQuery.NativeCPSRuntime
open NativeQuery.NativeChronologicalRuntime NativeQuery.NativeTerminalTrace
open Aperture.Bridge Aperture.KB
noncomputable section

def Agree (r : Nat→Nat) (xs : List Nat) : Prop :=
  ∀ j, j<xs.length → xs[j]?=some (r j)

theorem agreeAppend {r : Nat→Nat} {xs : List Nat} {n : Nat}
    (h : Agree r (xs++[n])) : Agree r xs ∧ r xs.length=n := by
  constructor
  · intro j hj
    have hh := h j (by simp; omega)
    rw [List.getElem?_append_left hj] at hh
    exact hh
  · have hh := h xs.length (by simp)
    rw [List.getElem?_append_right (Nat.le_refl _)] at hh
    simpa using hh.symm

theorem observedRun {rel : Nat→Nat→Prop} [DecidableRel rel] {start : State}
    {xs last bad q} (h : ObservedTrace actualObserver rel start xs last bad q)
    (r : Nat→Nat) (hr : Agree r xs) :
    Trace r 0 start.val xs.length q.val := by
  induction h with
  | root => exact .refl _ _
  | reply h a n ih =>
    obtain ⟨hxs,hn⟩ := agreeAppend hr
    obtain ⟨v,hv,hs⟩ := queryAtMacro _ n a
    have ht := ih hxs
    rw [List.length_append,List.length_singleton]
    apply traceTrans ht
    have hv' : Selected _ (some (r _)) v := hn.symm ▸ hv
    exact .ask hv' (fromSilent hs)

theorem observedLast {rel : Nat→Nat→Prop} [DecidableRel rel] {start : State}
    {xs last bad q} (h : ObservedTrace actualObserver rel start xs last bad q) :
    xs.getLast?=last := by
  cases h <;> simp [List.getLast?_append]

theorem observedGood {rel : Nat→Nat→Prop} [DecidableRel rel] {start : State}
    {xs last bad q} (h : ObservedTrace actualObserver rel start xs last bad q)
    (hb : bad=false) (r : Nat→Nat) (hr : Agree r xs) :
    ∀ j, j+1<xs.length → rel (r (j+1)) (r j) := by
  induction h with
  | root => intro j hj; simp at hj
  | reply h a n ih =>
    rename_i xs last bad q
    obtain ⟨hxs,hn⟩ := agreeAppend hr
    have hp : bad=false ∧ badReply rel last n=false := by cases bad <;> simp_all
    intro j hj
    have hj' : j+1≤xs.length := by simp at hj; omega
    by_cases ej : j+1<xs.length
    · exact ih hp.1 hxs j ej
    · have e : j+1=xs.length := by omega
      have hjx : j<xs.length := by omega
      have hlast : last=some (r j) := by
        rw [←observedLast h,List.getLast?_eq_getElem?,show xs.length-1=j by omega]
        exact hxs j hjx
      have he := hp.2
      rw [hlast] at he
      have : rel n (r j) := by simpa [badReply] using he
      rw [e,hn]
      exact this

theorem terminalNoStep (q : State) (h : active q=false) :
    ∀ o v, ¬Selected q.val o v := by
  intro o v hv
  cases o with
  | none => exact q.property.2 ⟨v,hv⟩
  | some n =>
    have e := (activeIff q n).2 ⟨v,hv⟩
    rw [h] at e
    contradiction

def listStream (xs : List Nat) (j : Nat) := xs[j]?.getD 0
theorem listStreamAgrees (xs : List Nat) : Agree (listStream xs) xs := by
  intro j hj
  simp [listStream,List.getElem?_eq_getElem hj]

/-- Numerical first failure of an actual compiled source on every
stream gives all-descending-prefix coverage of its native chart. -/
theorem terminalFailureOfRuntime (p : PR 2) (t : Term) (start : State)
    (ht : Silent t start.val)
    (run : ∀ r : Nat→Nat, ∃ j u, Failure p r j u ∧ RunsTo r 0 t j u) :
    TerminalFailure actualObserver (fun a b=>test p a b=1) start := by
  intro xs last bad q h hq
  cases e : bad
  · let r := listStream xs
    have ha := listStreamAgrees xs
    have ho := observedRun h r ha
    have hterminal := traceTrans (fromSilent (r:=r) (i:=0) ht) ho
    obtain ⟨j,u,hbad,v,hv,_⟩ := run r
    have hj := terminalIndexBound hterminal (terminalNoStep q hq) j v hv
    obtain ⟨h2,_,hf,_⟩ := hbad
    have hs := observedGood h e r ha (j-2) (by omega)
    have he : j-2+1=j-1 := by omega
    rw [he] at hs
    exact False.elim (hf hs)
  · rfl

#print axioms observedRun
#print axioms observedGood
#print axioms terminalFailureOfRuntime
open NativeLongAsk.FinitePlan.Numeric
open NativeQuery.NativeSourceReceiptExact
open NativeQuery.NativeChronologicalOracle
open NativeQuery.NativeReaderClosedness
open Aperture.Levels

theorem silentLiteralTrace {t u : Term} (h : Silent t u) :
    LiteralSourceTrace (HistoricalCodec.tCode t) (HistoricalCodec.tCode u) := by
  induction h with
  | refl => exact .nil _
  | step h _ ih => exact .step (receiptComplete h) ih

theorem gradeRootOfRuntime {k : Nat} (i : Present k)
    (run : ∀ r : Nat→Nat, ∃ j u, Failure i.code r j u ∧
      RunsTo r 0 (proofReader i.toInput).term j u) :
    ∃ q : State, GradeRoot k q ∧ TerminalFailure actualObserver (presentRelation i) q := by
  let t := (proofReader i.toInput).term
  have hc := readerClosed i.toInput
  have ha := typedAcc (Aperture.Tier.Native.Ask.Static.twoSorts i.toInput) t CN hc.1 hc.2
  obtain ⟨q,hq⟩ := normalize t ha
  refine ⟨q,⟨t,CN,hc.1,hc.2,silentLiteralTrace hq⟩,?_⟩
  exact terminalFailureOfRuntime i.code t q hq run

#print axioms silentLiteralTrace
#print axioms gradeRootOfRuntime


end
end NativeLongAsk.HistoricalQuietGraph
