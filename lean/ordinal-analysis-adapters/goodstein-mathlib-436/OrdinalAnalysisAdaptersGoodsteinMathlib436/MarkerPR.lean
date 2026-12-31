import OrdinalAnalysisAdaptersGoodsteinMathlib436.Readout
import OrdinalAnalysisAdaptersGoodsteinMathlib436.Termination
import PAAnalysis.OrdinalCoding

/-! Literal primitive-recursive numerical codes for the actual PA
ordinal markers along the hereditary Goodstein run.  All Coding.code equality
is with the existing PAAnalysis.OrdinalCoding.code, not an alternate
coding format. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein
open BeeperPA.Ordinal BeeperPA.Ordinal.Coding
open Aperture Bridge Aperture.ComputabilityBridge
open BlockTerm

def consCode (e r : Nat) := Aperture.Batch.encode e r+1

theorem triPR : Primrec Aperture.Batch.tri := by
  apply (Primrec.nat_rec₁ 0 ((Primrec.succ.comp (Primrec.nat_add.comp Primrec.snd Primrec.fst)).to₂)).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [Aperture.Batch.tri,ih]

theorem consCodePR : Primrec₂ consCode :=
  Primrec.succ.comp (Primrec.nat_add.comp (triPR.comp Primrec.nat_add) Primrec.snd)

def repeatCode (e r : Nat) : Nat→Nat
  | 0 => r
  | n+1 => consCode e (repeatCode e r n)

theorem repeatCodePR : Primrec (fun t : Nat × Nat × Nat => repeatCode t.1 t.2.1 t.2.2) := by
  let P := Nat × Nat
  have step : Primrec₂ (fun (a : P) (p : Nat × Nat) => consCode a.1 p.2) :=
    consCodePR.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
  have recP : Primrec₂ (fun (a : P) n => repeatCode a.1 a.2 n) := by
    apply (Primrec.nat_rec Primrec.snd step).of_eq
    intro a n
    induction n with
    | zero => rfl
    | succ n ih => simp [repeatCode,ih]
  exact recP.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)

theorem repeatCodeExact (e r : RawE0) (n : Nat) : repeatCode (Coding.code e) (Coding.code r) n=Coding.code (prepend e n r) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repeatCode,prepend,ih,consCode,code_cons]

def digitCodes (b n : Nat) (h : List Nat) : Nat→Nat
  | 0 => 0
  | i+1 => repeatCode (h.getD i 0) (digitCodes b n h i) (digit b n i)

theorem digitPR : Primrec (fun t : Nat × Nat × Nat => digit t.1 t.2.1 t.2.2) := by
  unfold digit
  exact Primrec.nat_mod.comp
    (Primrec.nat_div.comp (Primrec.fst.comp Primrec.snd)
      (powPR.comp Primrec.fst (Primrec.snd.comp Primrec.snd))) Primrec.fst

theorem digitCodesPR : Primrec (fun t : Nat × Nat × List Nat × Nat => digitCodes t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  let P := Nat × Nat × List Nat
  let e : Primrec (fun t : P × Nat × Nat => t.1.2.2.getD t.2.1 0) :=
    (Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd)
  let k : Primrec (fun t : P × Nat × Nat => digit t.1.1 t.1.2.1 t.2.1) :=
    digitPR.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair (Primrec.fst.comp Primrec.snd)))
  have step : Primrec₂ (fun (a : P) (t : Nat × Nat) => repeatCode (a.2.2.getD t.1 0) t.2 (digit a.1 a.2.1 t.1)) :=
    repeatCodePR.comp (e.pair ((Primrec.snd.comp Primrec.snd).pair k))
  have h : Primrec₂ (fun (a : P) i => digitCodes a.1 a.2.1 a.2.2 i) := by
    apply (Primrec.nat_rec (Primrec.const (0:Nat)) step).of_eq
    intro a i
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg (fun z => repeatCode (a.2.2.getD i 0) z (digit a.1 a.2.1 i)) ih
  exact h.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

theorem digitCodesExact (b n k : Nat) (h : List BlockTerm) :
    digitCodes b n (h.map (Coding.code ∘ raw)) k=Coding.code ((digitBlocks b n (fun e => h.getD e .zero) k).raw) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have mapGet : (h.map (Coding.code ∘ raw)).getD k 0=Coding.code ((h.getD k .zero).raw) := by
      by_cases lt : k<h.length
      · simp [lt,Function.comp_def]
      · simp [List.getD,lt,Function.comp_def,raw]
    rw [digitCodes,mapGet,ih,repeatCodeExact,digitBlocks]
    by_cases z : digit b n k=0
    · simp [z,prepend]
    · simp [z,raw]

def historyCodes (b : Nat) : Nat→List Nat
  | 0 => []
  | n+1 => let h := historyCodes b n
    h ++ [digitCodes b n h n]

theorem historyCodesPR : Primrec₂ historyCodes := by
  let v : Primrec (fun t : Nat × Nat × List Nat => digitCodes t.1 t.2.1 t.2.2 t.2.1) :=
    digitCodesPR.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.snd.comp Primrec.snd).pair (Primrec.fst.comp Primrec.snd))))
  have step : Primrec₂ (fun (b : Nat) (t : Nat × List Nat) => t.2 ++ [digitCodes b t.1 t.2 t.1]) :=
    Primrec.list_concat.comp (Primrec.snd.comp Primrec.snd) v
  apply (Primrec.nat_rec (Primrec.const ([]:List Nat)) step).of_eq
  intro b n
  induction n with
  | zero => rfl
  | succ n ih => simp [historyCodes,ih]

theorem historyCodesExact (b n : Nat) : historyCodes b n=(termHistory b n).map (Coding.code ∘ raw) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [historyCodes,termHistory,List.map_append,List.map_cons,List.map_nil,Function.comp_apply]
    rw [ih,digitCodesExact]

def readoutCode (b n : Nat) : Nat := digitCodes b n (historyCodes b n) n

theorem readoutCodeExact (b n : Nat) : readoutCode b n=Coding.code ((readout b n).raw) := by
  unfold readoutCode readout
  rw [historyCodesExact,digitCodesExact]

theorem readoutCodePR : Primrec₂ readoutCode := by
  let hc : Primrec (fun t : Nat × Nat => historyCodes t.1 t.2) := historyCodesPR
  exact digitCodesPR.comp (Primrec.fst.pair (Primrec.snd.pair (hc.pair Primrec.snd)))

def markerCode (n i : Nat) : Nat := readoutCode (n+2+i) (run n i)

theorem markerCodeExact (n i : Nat) : markerCode n i=Coding.code (rawMarker n i) := readoutCodeExact _ _

theorem markerCodePR : Primrec₂ markerCode :=
  readoutCodePR.comp (Primrec.nat_add.comp (Primrec.succ.comp (Primrec.succ.comp Primrec.fst)) Primrec.snd) runPR

theorem literalMarkerCode : ∃ p : PR 2, ∀ n i, test p n i=Coding.code (rawMarker n i) := by
  obtain ⟨p,h⟩ := literalPR₂ markerCodePR
  exact ⟨p,fun n i => (h n i).trans (markerCodeExact n i)⟩

/-- Literal numerical target checks on all actual marker codes, with
strict descent at every positive raw simulator step. -/
theorem literalMarkerCertificate : ∃ p : PR 2,
    (∀ n i, test p n i=Coding.code (rawMarker n i)) ∧
    (∀ n i, Aperture.Code.unary validCode (test p n i)=1) ∧
    ∀ n i, 0<run n i → test strictCode (test p n (i+1)) (test p n i)=1 := by
  obtain ⟨p,h⟩ := literalMarkerCode
  refine ⟨p,h,?_,?_⟩
  · intro n i
    rw [h,valid_exact,rawMarkerCNF]
    rfl
  · intro n i pos
    rw [h,h,strict_exact,rawMarkerCNF,rawMarkerCNF,strictRawStep n i pos]
    rfl

#print axioms markerCodeExact
#print axioms literalMarkerCode
#print axioms literalMarkerCertificate
end OrdinalProperties.Goodstein
