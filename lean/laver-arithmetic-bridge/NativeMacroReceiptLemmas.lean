import NativeReceiptAlignment
import SelectedReceipt

namespace NativeQuery.NativeMacroReceiptExact
open NativeLongAsk NativeLongAsk.ReceiptProofPlan
open NativeLongAsk.ReceiptProofPlan.Numeric NativeLazyReceipt
open NativeLazyReceipt.ReceiptPairing Aperture.Bridge Aperture.Code Aperture.MarkerAddress
open NativeQuery.NativeSourceReceiptExact
noncomputable section

abbrev markerNative := NativeLongAsk.FinitePlan.Numeric.HistoricalCodec.markerNative
abbrev currentCode := NativeLongAsk.FinitePlan.Numeric.HistoricalCodec.tCode

def NoSilent (t : Term) := ∀ u, ¬ Selected t none u

theorem quietIff (t : Term) : quiet t = true ↔ NoSilent t := by
  rw [quietMode]
  constructor
  · intro h u hu
    exact h (mode_selected hu)
  · intro h hm
    obtain ⟨u,hu⟩ := mode_total t none hm
    exact h u hu

theorem chainSound {t u : Term} {rs : List SourceReceipt}
    (h : SilentReceiptChain t rs u) : Silent t u := by
  induction h with
  | nil => exact .refl _
  | cons hb ha hk hl h ih =>
    have e := SourceReceipt.sound _ hk
    rw [hb,ha,hl] at e
    exact .step e ih

theorem chainComplete {t u : Term} (h : Silent t u) :
    ∃ rs : List SourceReceipt, SilentReceiptChain t rs u := by
  induction h with
  | refl t => exact ⟨[],.nil t⟩
  | step h h' ih =>
    obtain ⟨r,hb,ha,hl,hk⟩ := NativeQuery.SelectedReceipt.sourceReceipt h
    obtain ⟨rs,hr⟩ := ih
    exact ⟨r::rs,.cons hb ha hk hl hr⟩

theorem checkSilentComplete {t u : Term} {rs : List SourceReceipt}
    (h : SilentReceiptChain t rs u) (hq : quiet u=true) :
    checkSilent t rs=some u := by
  induction h with
  | nil => simp [checkSilent,hq]
  | cons hb ha hk hl chain ih => simp [checkSilent,hb,ha,hk,hl,ih hq]

theorem checkMacroComplete {q u t : Term} {n : Nat}
    (hq : NoSilent q) (h : Selected q (some n) u)
    (hs : Silent u t) (ht : NoSilent t) :
    ∃ m : MacroCode, checkMacro q n m = some t := by
  obtain ⟨r,hb,ha,hl,hk⟩ := NativeQuery.SelectedReceipt.sourceReceipt h
  obtain ⟨rs,hr⟩ := chainComplete hs
  refine ⟨⟨r,rs⟩,?_⟩
  simp [checkMacro,(quietIff _).mpr hq,hb,ha,hl,hk,
    checkSilentComplete hr ((quietIff _).mpr ht)]

theorem termFlagExact (n : Nat) :
    unary (syntaxFlagPR .term) n=1 ↔ ∃ t : Term,tCode t=n := by
  rw [actualSyntaxFlagExact]
  change (decTerm (treeDecode n)).isSome=true ↔ _
  cases e : decTerm (treeDecode n) with
  | none =>
    constructor
    · simp
    · rintro ⟨t,rfl⟩
      simp [tCode,tree_roundtrip] at e
  | some t =>
    constructor
    · intro _
      exact ⟨t,by rw [tCode,encTerm_of_dec e,treeDecode_inverse]⟩
    · intro _;rfl

theorem macroFlagExact (n : Nat) :
    unary (syntaxFlagPR .macro) n=1 ↔ ∃ m : MacroCode,mCode m=n := by
  rw [actualSyntaxFlagExact]
  change (decMacro (treeDecode n)).isSome=true ↔ _
  cases e : decMacro (treeDecode n) with
  | none =>
    constructor
    · simp
    · rintro ⟨m,rfl⟩
      simp [mCode,tree_roundtrip] at e
  | some m =>
    constructor
    · intro _
      exact ⟨m,by rw [mCode,encMacro_of_dec e,treeDecode_inverse]⟩
    · intro _;rfl

theorem leastPositive (p : Nat→Nat) (n : Nat) (h : p n≠0) :
    ∃ c, c≤n ∧ p c≠0 ∧ ∀ j<c,p j=0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ j<n,p j≠0
    · obtain ⟨j,hj,hj'⟩ := e
      obtain ⟨c,hc,hc',hz⟩ := ih j hj hj'
      exact ⟨c,by omega,hc',hz⟩
    · refine ⟨n,by omega,h,?_⟩
      intro j hj
      exact Classical.byContradiction (fun hz => e ⟨j,hj,hz⟩)

#print axioms quietIff
#print axioms chainComplete
#print axioms checkMacroComplete
end
end NativeQuery.NativeMacroReceiptExact
