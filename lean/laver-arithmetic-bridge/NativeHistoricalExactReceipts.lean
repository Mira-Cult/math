import NativeHistoricalQuietGraph
import NativeMarkerClassIso
import NativeMacroReceiptExact

/-! Exact source-receipt adapter for the literal historical marker.
No source-type soundness, clock rank, or global well-foundedness
principle occurs in the receipt bridge. The two local status facts
are the numerical source-step and finite silent-trace theorems. -/
namespace NativeLongAsk.HistoricalQuietGraph
open NativeLongAsk.QuietGraph NativeLazyReceipt NativeLazyReceipt.Semantic
open NativeLongAsk.FinitePlan.Numeric.HistoricalCodec
open Aperture Aperture.MarkerAddress NativeMarkerClassIso
noncomputable section

def stateCode (q : State) : Nat := tCode q.val

theorem silentAccessible {t u : Term} (h : Silent t u)
    (a : Acc StepRel t) : Acc StepRel u := by
  induction h with
  | refl => exact a
  | step hs ht ih => exact ih (a.inv ⟨none,hs⟩)

theorem replyIndex (i : Nat) : (Batch.decode i).2 = (diagPair i).1 := by
  rw [←NativeMarkerClassIso.decodeEq,NativeGraphSource.diagSwap]

def StatusSound : Prop :=
  ∀ q i c u, status markerNative (tCode q) i c=u+1 →
    ∃ t v : Term, tCode t=u ∧ (∀ w, ¬Selected q none w) ∧
      Selected q (some (Batch.decode i).2) v ∧ Silent v t ∧
      (∀ w, ¬ Selected t none w)

def AcceptedComplete : Prop :=
  ∀ {q v t : Term} {i : Nat}, (∀ w, ¬Selected q none w) →
    Selected q (some (Batch.decode i).2) v → Silent v t →
    (∀ w, ¬ Selected t none w) →
    ∃ c : Nat, accepts markerNative (tCode q) (i,c)=true

theorem exactReceipts (sound : StatusSound) (complete : AcceptedComplete) :
    ExactSourceReceipts markerNative source stateCode where
  sound := by
    intro q i c h
    have nz : status markerNative (stateCode q) i c ≠ 0 := by
      have hh := h
      simp [accepts,List.all_eq_true] at hh
      exact hh.1
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero nz
    have hu' : status markerNative (tCode q.val) i c=u+1 := hu
    obtain ⟨t,v,hcode,hq,hs,ht,hquiet⟩ := sound q.val i c u hu'
    rw [replyIndex i] at hs
    have a := (activeIff q (diagPair i).1).2 ⟨v,hs⟩
    let p : State := ⟨t,silentAccessible ht (q.property.1.inv ⟨_,hs⟩),
      fun ⟨w,hw⟩ => hquiet w hw⟩
    have e := queryAtUnique q p (diagPair i).1 a ⟨v,hs,ht⟩
    refine ⟨a,?_⟩
    change status markerNative (tCode q.val) i c=tCode (queryAt q (diagPair i).1).val+1
    rw [e,hu']
    exact congrArg (·+1) hcode.symm
  complete := by
    intro q i a
    let p := queryAt q (diagPair i).1
    have h := queryAtMacro q (diagPair i).1 a
    obtain ⟨v,hv,hs⟩ := h
    rw [←replyIndex i] at hv
    exact complete (fun w hw=>q.property.2 ⟨w,hw⟩) hv hs
      (fun w hw=>p.property.2 ⟨w,hw⟩)

theorem historicalExactReceipts : ExactSourceReceipts markerNative source stateCode :=
  exactReceipts NativeQuery.NativeMacroReceiptExact.statusSound
    (fun hq h hs ht=>NativeQuery.NativeMacroReceiptExact.acceptedExists hq h hs ht)

#print axioms historicalExactReceipts
#print axioms silentAccessible
#print axioms exactReceipts
end
end NativeLongAsk.HistoricalQuietGraph
