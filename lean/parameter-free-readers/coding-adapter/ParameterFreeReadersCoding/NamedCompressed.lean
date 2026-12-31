import ParameterFreeReadersCoding.ProofSafetyNamedSource
import ParameterFreeReadersCoding.AdmissibleConfig
import ParameterFreeReadersCoding.ProofSafetyExtremeAlias
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 512
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB Numeric
open _root_.ParameterFreeReaders.Buchholz.ID.ND (compressedBank compressedHistoryTop compressedBankScoped)
variable {B : Bank}
derive_safety terminalWitnessed
derive_safety FixedWitnessedSource.config

noncomputable def namedConfigWithSupport (history : PR 2) (p : PR 3) (i : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    {D : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (names : Nat→Formula) (hNames : ClosedNames names)
    (aliasProof : ∀ n C, D[n]?=some C → AliasWitnessProof B (runtimeTruth history p) (codedRuntimeSymbols i) names n C)
    (allow : Nat→Bool) (hAlias : ∀ n C h,(aliasProof n C h).allowed allow)
    (h : PositiveTyped D [] t A) (ρ : Nat→Formula) :
    { d : StandardProof B (runtimeTruth history p) [.row i (.num (configCode (.eval t [] .done))) true] // d.leastAllowed allow=true } := by
  let w:=Classical.choice (namedSourceSafe history p i hB hi bank names hNames aliasProof allow hAlias h (by simp))
  refine ⟨w.val.fixed.config history p i hB hi names ρ,?_⟩
  apply FixedWitnessedSource.config_safe
  intro R e k W
  apply SourceWith.fixed_safe
  exact w.property

noncomputable def aliasFreeCompressedHistory (p : PR 3) {t : ParameterFreeReaders.Term} {A : NamedTy}
    (h : PositiveTyped [] [] t A) :
    StandardProof (compressedBank simpleBank p t eqSymbol) (runtimeTruth (augmentedHistoryPR p t) p) [.row 0 (.num 0) true] := by
  let w:=namedConfigWithSupport (B:=simpleBank) (augmentedHistoryPR p t) p 2 rfl (by decide) (Acyclic.nil) (fun _=>truePred)
    (by intro i n hn; cases hn) (fun n C he=>by simp at he) (fun i=>i != 2)
    (by intro n C he; simp at he) h (fun _=>truePred)
  exact compressedHistoryTop simpleBank (runtimeParity _ _) p t (truthHistory _ _) ltSymbol eqSymbol stepSymbol
    (truthLt _ _) (truthEq _ _) (truthStep _ _) (by decide) rfl rfl rfl w.val w.property

noncomputable def aliasFreeCompressedLabel (p : PR 3) {t : ParameterFreeReaders.Term} {A : NamedTy}
    (h : PositiveTyped [] [] t A) (xs : List Nat) (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) : Buchholz.Term :=
  readerConventionalLabel p t (compressedBank simpleBank p t eqSymbol) (compressedBankScoped _ _ _ _ simpleBankScoped)
    _ 0 (truthHistory _ _) rfl (aliasFreeCompressedHistory p h) xs hx

theorem aliasFreeCompressedLabelStrict (p : PR 3) {t : ParameterFreeReaders.Term} {A : NamedTy}
    (h : PositiveTyped [] [] t A) (xs : List Nat) (n : Nat)
    (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs)
    (hy : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) (xs++[n])) :
    Buchholz.LT (aliasFreeCompressedLabel p h (xs++[n]) hy) (aliasFreeCompressedLabel p h xs hx) :=
  readerConventionalLabelStrict p t (compressedBank simpleBank p t eqSymbol)
    (compressedBankScoped _ _ _ _ simpleBankScoped) _ 0 (truthHistory _ _) rfl (aliasFreeCompressedHistory p h) xs n hx hy

theorem aliasFreeCompressedLabelLegal (p : PR 3) {t : ParameterFreeReaders.Term} {A : NamedTy}
    (h : PositiveTyped [] [] t A) (xs : List Nat)
    (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) :
    let a:=aliasFreeCompressedLabel p h xs hx
    Buchholz.Legal a ∧ Buchholz.LT a (Buchholz.D 1 .zero) ∧
    Buchholz.LT a (Buchholz.D 0 (Buchholz.B 1 (3+(aliasFreeCompressedHistory p h).compileClosed.degree))) :=
  readerConventionalLabelLegal p t (compressedBank simpleBank p t eqSymbol)
    (compressedBankScoped _ _ _ _ simpleBankScoped) _ 0 (truthHistory _ _) rfl (aliasFreeCompressedHistory p h) xs hx

/-- Named banks consisting of actual universal extreme candidates need
no extra leastness rows: their finite witness dictionaries are logical. -/
noncomputable def extremeNamedCompressedHistory (p : PR 3) {D : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (hD : ∀ (n : Nat) C,D[n]?=some C → C=extremePoly)
    (h : PositiveTyped D [] t A) :
    StandardProof (compressedBank simpleBank p t eqSymbol) (runtimeTruth (augmentedHistoryPR p t) p) [.row 0 (.num 0) true] := by
  let s:=codedRuntimeSymbols 2
  let d : ∀ n C,D[n]?=some C → AliasWitnessProof simpleBank (runtimeTruth (augmentedHistoryPR p t) p) s (fun _=>extremePred s) n C :=
    fun n C he=>by have e:=hD n C he; subst C; exact extremeAliasProof _ p s _ n rfl
  have hd : ∀ n C he,(d n C he).allowed (fun i=>i != 2) := by
    intro n C he
    have e:=hD n C he; subst C
    change (extremeAliasProof _ p s _ n rfl).allowed _
    apply extremeAliasProof_safe
  let w:=namedConfigWithSupport (B:=simpleBank) (augmentedHistoryPR p t) p 2 rfl (by decide) bank (fun _=>extremePred s)
    (extremeClosed s) d (fun i=>i != 2) hd h (fun _=>truePred)
  exact compressedHistoryTop simpleBank (runtimeParity _ _) p t (truthHistory _ _) ltSymbol eqSymbol stepSymbol
    (truthLt _ _) (truthEq _ _) (truthStep _ _) (by decide) rfl rfl rfl w.val w.property

noncomputable def extremeNamedCompressedLabel (p : PR 3) {D : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (hD : ∀ (n : Nat) C,D[n]?=some C → C=extremePoly) (h : PositiveTyped D [] t A)
    (xs : List Nat) (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) : Buchholz.Term :=
  readerConventionalLabel p t (compressedBank simpleBank p t eqSymbol) (compressedBankScoped _ _ _ _ simpleBankScoped)
    _ 0 (truthHistory _ _) rfl (extremeNamedCompressedHistory p bank hD h) xs hx

theorem extremeNamedCompressedLabelStrict (p : PR 3) {D : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (hD : ∀ (n : Nat) C,D[n]?=some C → C=extremePoly) (h : PositiveTyped D [] t A)
    (xs : List Nat) (n : Nat) (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs)
    (hy : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) (xs++[n])) :
    Buchholz.LT (extremeNamedCompressedLabel p bank hD h (xs++[n]) hy) (extremeNamedCompressedLabel p bank hD h xs hx) :=
  readerConventionalLabelStrict p t (compressedBank simpleBank p t eqSymbol)
    (compressedBankScoped _ _ _ _ simpleBankScoped) _ 0 (truthHistory _ _) rfl (extremeNamedCompressedHistory p bank hD h) xs n hx hy

theorem extremeNamedCompressedLabelLegal (p : PR 3) {D : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (hD : ∀ (n : Nat) C,D[n]?=some C → C=extremePoly) (h : PositiveTyped D [] t A)
    (xs : List Nat) (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) :
    let a:=extremeNamedCompressedLabel p bank hD h xs hx
    Buchholz.Legal a ∧ Buchholz.LT a (Buchholz.D 1 .zero) ∧
    Buchholz.LT a (Buchholz.D 0 (Buchholz.B 1 (3+(extremeNamedCompressedHistory p bank hD h).compileClosed.degree))) :=
  readerConventionalLabelLegal p t (compressedBank simpleBank p t eqSymbol)
    (compressedBankScoped _ _ _ _ simpleBankScoped) _ 0 (truthHistory _ _) rfl (extremeNamedCompressedHistory p bank hD h) xs hx

#print axioms extremeNamedCompressedHistory
#print axioms extremeNamedCompressedLabelStrict
#print axioms extremeNamedCompressedLabelLegal
#print axioms namedConfigWithSupport
#print axioms aliasFreeCompressedHistory
#print axioms aliasFreeCompressedLabelStrict
#print axioms aliasFreeCompressedLabelLegal
end ParameterFreeReaders.Buchholz.ID.Candidates
