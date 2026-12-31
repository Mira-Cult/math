import ParameterFreeReadersCoding.NamedCompressed
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Numeric
open _root_.ParameterFreeReaders.Buchholz.ID.ND (compressedBank compressedHistoryTop compressedBankScoped compressedBankLength accessibilityOperatorAt)

/-- Actual finite source closure with its original alias accessibility
rows. Only explicit source dictionary proofs and their checked support
are needed, not any semantic candidate-existence or rank assumption. -/
noncomputable def supportedNamedHistory (p : PR 3) {D : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (B : Bank) (hLen : 3≤B.operators.length)
    (h₀ : B.operator 0=accessibilityOperatorAt 0 0)
    (h₁ : B.operator 1=accessibilityOperatorAt 1 ltSymbol)
    (h₂ : B.operator 2=configOperator 2 stepSymbol)
    (bank : Acyclic D) (names : Nat→Formula) (hNames : ClosedNames names)
    (ali : ∀ n C,D[n]?=some C→AliasWitnessProof B (runtimeTruth (augmentedHistoryPR p t) p) (codedRuntimeSymbols 2) names n C)
    (hAli : ∀ n C he,(ali n C he).allowed (fun i=>i != 2))
    (h : PositiveTyped D [] t A) :
    StandardProof (compressedBank B p t eqSymbol) (runtimeTruth (augmentedHistoryPR p t) p) [.row 0 (.num 0) true] := by
  let w:=namedConfigWithSupport (B:=B) (augmentedHistoryPR p t) p 2 h₂ (by omega) bank names hNames ali (fun i=>i != 2) hAli h (fun _=>truePred)
  exact compressedHistoryTop B (runtimeParity _ _) p t (truthHistory _ _) ltSymbol eqSymbol stepSymbol
    (truthLt _ _) (truthEq _ _) (truthStep _ _) hLen h₀ h₁ h₂ w.val w.property

noncomputable def supportedNamedLabel (p : PR 3) {D : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (B : Bank) (hScope : B.scoped) (hLen : 3≤B.operators.length)
    (h₀ : B.operator 0=accessibilityOperatorAt 0 0)
    (h₁ : B.operator 1=accessibilityOperatorAt 1 ltSymbol)
    (h₂ : B.operator 2=configOperator 2 stepSymbol)
    (bank : Acyclic D) (names : Nat→Formula) (hNames : ClosedNames names)
    (ali : ∀ n C,D[n]?=some C→AliasWitnessProof B (runtimeTruth (augmentedHistoryPR p t) p) (codedRuntimeSymbols 2) names n C)
    (hAli : ∀ n C he,(ali n C he).allowed (fun i=>i != 2))
    (h : PositiveTyped D [] t A) (xs : List Nat)
    (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) : Buchholz.Term :=
  readerConventionalLabel p t (compressedBank B p t eqSymbol) (compressedBankScoped _ _ _ _ hScope) _ 0 (truthHistory _ _) rfl
    (supportedNamedHistory p B hLen h₀ h₁ h₂ bank names hNames ali hAli h) xs hx

theorem supportedNamedLabelStrict (p : PR 3) {D : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (B : Bank) (hScope : B.scoped) (hLen : 3≤B.operators.length)
    (h₀ : B.operator 0=accessibilityOperatorAt 0 0)
    (h₁ : B.operator 1=accessibilityOperatorAt 1 ltSymbol)
    (h₂ : B.operator 2=configOperator 2 stepSymbol)
    (bank : Acyclic D) (names : Nat→Formula) (hNames : ClosedNames names)
    (ali : ∀ n C,D[n]?=some C→AliasWitnessProof B (runtimeTruth (augmentedHistoryPR p t) p) (codedRuntimeSymbols 2) names n C)
    (hAli : ∀ n C he,(ali n C he).allowed (fun i=>i != 2))
    (h : PositiveTyped D [] t A) (xs : List Nat) (n : Nat)
    (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs)
    (hy : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) (xs++[n])) :
    Buchholz.LT (supportedNamedLabel p B hScope hLen h₀ h₁ h₂ bank names hNames ali hAli h (xs++[n]) hy)
      (supportedNamedLabel p B hScope hLen h₀ h₁ h₂ bank names hNames ali hAli h xs hx) :=
  readerConventionalLabelStrict p t (compressedBank B p t eqSymbol) (compressedBankScoped _ _ _ _ hScope) _ 0 (truthHistory _ _) rfl
    (supportedNamedHistory p B hLen h₀ h₁ h₂ bank names hNames ali hAli h) xs n hx hy

theorem supportedNamedLabelLegal (p : PR 3) {D : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (B : Bank) (hScope : B.scoped) (hLen : 3≤B.operators.length)
    (h₀ : B.operator 0=accessibilityOperatorAt 0 0)
    (h₁ : B.operator 1=accessibilityOperatorAt 1 ltSymbol)
    (h₂ : B.operator 2=configOperator 2 stepSymbol) (s : Nat) (hRows : B.operators.length=s+3)
    (bank : Acyclic D) (names : Nat→Formula) (hNames : ClosedNames names)
    (ali : ∀ n C,D[n]?=some C→AliasWitnessProof B (runtimeTruth (augmentedHistoryPR p t) p) (codedRuntimeSymbols 2) names n C)
    (hAli : ∀ n C he,(ali n C he).allowed (fun i=>i != 2))
    (h : PositiveTyped D [] t A) (xs : List Nat)
    (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) :
    let a:=supportedNamedLabel p B hScope hLen h₀ h₁ h₂ bank names hNames ali hAli h xs hx
    let d:=supportedNamedHistory p B hLen h₀ h₁ h₂ bank names hNames ali hAli h
    Buchholz.Legal a ∧ Buchholz.LT a (Buchholz.D 1 .zero) ∧
    Buchholz.LT a (Buchholz.D 0 (Buchholz.B (s+1) (3+d.compileClosed.degree))) := by
  have hl : (compressedBank B p t eqSymbol).operators.length=s+1 := by rw [compressedBankLength _ _ _ _ hLen,hRows]; omega
  have hh:=readerConventionalLabelLegal p t (compressedBank B p t eqSymbol) (compressedBankScoped _ _ _ _ hScope) _ 0 (truthHistory _ _) rfl
    (supportedNamedHistory p B hLen h₀ h₁ h₂ bank names hNames ali hAli h) xs hx
  dsimp only [supportedNamedLabel]
  rw [←hl]
  exact hh

#print axioms supportedNamedHistory
#print axioms supportedNamedLabelStrict
#print axioms supportedNamedLabelLegal
end ParameterFreeReaders.Buchholz.ID.Candidates
