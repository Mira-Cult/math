import NativeSourceReceiptExact
import NativeMacroReceiptLemmas

namespace NativeQuery.NativeMacroReceiptExact
open NativeLongAsk NativeLongAsk.ReceiptProofPlan
open NativeLongAsk.ReceiptProofPlan.Numeric NativeLazyReceipt
open NativeLazyReceipt.ReceiptPairing Aperture.Bridge Aperture.Code Aperture.MarkerAddress
open NativeQuery.NativeSourceReceiptExact
noncomputable section

theorem markerExact (p i c u : Nat) :
    status markerNative p i c=u+1 ↔
      ∃ q : Term, ∃ m : MacroCode, ∃ t : Term,
        currentCode q=p ∧ mCode m=c ∧ currentCode t=u ∧
        checkMacro q (Aperture.Batch.decode i).2 m=some t := by
  change status (nativeInterface
    (NativeLongAsk.FinitePlan.Numeric.macroPR
      NativeLongAsk.FinitePlan.Numeric.HistoricalCodec.quietPR
      NativeLongAsk.FinitePlan.Numeric.sourceRelPR)
    (NativeLongAsk.FinitePlan.Numeric.syntaxFlagPR .term)
    (NativeLongAsk.FinitePlan.Numeric.syntaxFlagPR .macro)) p i c = u+1 ↔ _
  rw [←macroPrEq,←flagTermEq,←flagMacroEq,nativeStatusPositive,
    termFlagExact,macroFlagExact]
  constructor
  · rintro ⟨⟨q,hq⟩,⟨m,hm⟩,hs⟩
    rw [←hq,←hm,actualMacroExact] at hs
    cases e : checkMacro q (Aperture.Batch.decode i).2 m with
    | none => simp [e] at hs
    | some t =>
      simp [e] at hs
      exact ⟨q,m,t,(termCodeEq q).symm.trans hq,hm,(termCodeEq t).symm.trans hs,e⟩
  · rintro ⟨q,m,t,rfl,rfl,rfl,h⟩
    unfold currentCode
    rw [←termCodeEq,←termCodeEq]
    refine ⟨⟨q,rfl⟩,⟨m,rfl⟩,?_⟩
    rw [actualMacroExact,h]

theorem statusSound (q : Term) (i c u : Nat)
    (h : status markerNative (currentCode q) i c = u+1) :
    ∃ t v : Term, currentCode t = u ∧ NoSilent q ∧
      Selected q (some (Aperture.Batch.decode i).2) v ∧ Silent v t ∧ NoSilent t := by
  obtain ⟨p,m,t,hp,hm,ht,hcheck⟩ := (markerExact _ _ _ _).mp h
  have e : p = q := (tCode_eq_iff _ _).mp (by rw [termCodeEq,termCodeEq]; exact hp)
  subst p
  obtain ⟨hq,hqt,hs,hchain⟩ := checkMacro_sound hcheck
  exact ⟨t,m.first.after,ht,(quietIff _).mp hq,hs,chainSound hchain,(quietIff _).mp hqt⟩

theorem statusComplete {q v t : Term} {i : Nat}
    (hq : NoSilent q) (h : Selected q (some (Aperture.Batch.decode i).2) v)
    (hs : Silent v t) (ht : NoSilent t) :
    ∃ c : Nat, status markerNative (currentCode q) i c = currentCode t + 1 := by
  obtain ⟨m,hm⟩ := checkMacroComplete hq h hs ht
  exact ⟨mCode m,(markerExact _ _ _ _).mpr ⟨q,m,t,rfl,rfl,rfl,hm⟩⟩

theorem acceptedExists {q v t : Term} {i : Nat}
    (hq : NoSilent q) (h : Selected q (some (Aperture.Batch.decode i).2) v)
    (hs : Silent v t) (ht : NoSilent t) :
    ∃ c, accepts markerNative (currentCode q) (i,c) = true := by
  obtain ⟨n,hn⟩ := statusComplete hq h hs ht
  obtain ⟨c,hc,hz,hl⟩ := leastPositive (status markerNative (currentCode q) i) n (by rw [hn]; omega)
  refine ⟨c,?_⟩
  simp [accepts,hz,List.all_eq_true]
  exact hl

#print axioms markerExact
#print axioms statusSound
#print axioms statusComplete
#print axioms acceptedExists
end
end NativeQuery.NativeMacroReceiptExact
