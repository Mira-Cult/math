import ParameterFreeReadersCoding.AdmissiblePositive
import ParameterFreeReadersCoding.PositiveReaderConfig
import ParameterFreeReadersCoding.WitnessedExtremeAlias
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.KB ParameterFreeReaders Numeric
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp theoremIn allElim impElim orRight)
open _root_.ParameterFreeReaders.Buchholz.ID.ND (historyTopFromConfig)
variable {B : Bank}
def FixedWitnessedSource.config (history : PR 2) (p : PR 3) (i : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    {t : ParameterFreeReaders.Term} {A : NamedTy}
    (names ρ : Nat→Formula)
    (d : FixedWitnessedSource B (runtimeTruth history p) (codedRuntimeSymbols i) names [] (termCode t) A) :
    StandardProof B (runtimeTruth history p) [.row i (.num (configCode (.eval t [] .done))) true] := by
  let s:=codedRuntimeSymbols i
  let G:=structuredGood s A names ρ (.num (pack [0])) .dummy
  have h:=d ρ (.num 0) (.num (pack [0])) .dummy
  have g:=terminalWitnessed history p i A names ρ .dummy hB hi
  have hE : Derives B (runtimeTruth history p) [] (evalOK s (.num (termCode t)) (.num 0) (.num (pack [0]))) := by
    apply useSequent [G] h
    intro a ha; have he:=List.mem_singleton.mp ha; subst a; exact g
  let c := configCode (.eval t [] .done)
  have e : c=pack [0,termCode t,0,pack [0]] := by simp only [c,configCode,envCode_nil,stackCode]
  change Derives B (runtimeTruth history p) [] (graphOK i 11 [.num (termCode t),.num 0,.num (pack [0])]) at hE
  have hA:=allElim (.num c) hE
  change Derives B (runtimeTruth history p) [] (_root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND.imp
    (.arith 11 [.num (termCode t),.num 0,.num (pack [0]),.num c] true) (.row i (.num c) true)) at hA
  have hG : Derives B (runtimeTruth history p) [] (.arith 11 [.num (termCode t),.num 0,.num (pack [0]),.num c] true) := by
    apply theoremIn
    apply StandardProof.arithmetic
    intro env
    change runtimeTruth history p 11 [termCode t,0,pack [0],c]=true
    exact (truthEval _ _ _ _ _ _).mpr e
  exact impElim hA hG


noncomputable def namedConfig (history : PR 2) (p : PR 3) (i : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    {D : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (names : Nat→Formula) (hNames : ClosedNames names)
    (aliasProof : ∀ n C, D[n]?=some C → AliasWitnessProof B (runtimeTruth history p) (codedRuntimeSymbols i) names n C)
    (h : PositiveTyped D [] t A) (ρ : Nat→Formula) :
    StandardProof B (runtimeTruth history p) [.row i (.num (configCode (.eval t [] .done))) true] :=
  (Classical.choice (namedSource history p i hB hi bank names hNames aliasProof h (by simp))).fixed.config history p i hB hi names ρ

theorem extremeClosed (s : RuntimeSymbols) : ClosedNames (fun _=>extremePred s) := by
  intro i n hn
  have h : (extremePred s).free=[0,0] := by rfl
  rw [h] at hn
  simpa using hn

/-- Unconditional ordinary source proof for genuine named banks whose
declarations are the universally quantified type ∀X.X. -/
noncomputable def extremeNamedConfig (history : PR 2) (p : PR 3) (i : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    {D : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (hD : ∀ (n : Nat) C,D[n]?=some C → C=extremePoly)
    (h : PositiveTyped D [] t A) :
    StandardProof B (runtimeTruth history p) [.row i (.num (configCode (.eval t [] .done))) true] :=
  namedConfig history p i hB hi bank (fun _=>extremePred (codedRuntimeSymbols i))
    (extremeClosed _) (fun n C he=>by
      have e:=hD n C he; subst C
      exact extremeAliasProof history p _ _ n rfl) h (fun _=>truePred)

noncomputable def extremeNamedHistory (p : PR 3) {D : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (hD : ∀ (n : Nat) C,D[n]?=some C → C=extremePoly)
    (h : PositiveTyped D [] t A) :
    StandardProof simpleBank (runtimeTruth (augmentedHistoryPR p t) p) [.row 0 (.num 0) true] :=
  historyTopFromConfig (runtimeParity _ _) p t (truthHistory _ _) 2 1 ltSymbol eqSymbol stepSymbol
    (truthLt _ _) (truthEq _ _) (truthStep _ _) rfl (by decide) rfl (by decide) rfl (by decide)
    (extremeNamedConfig _ p 2 rfl (by decide) bank hD h)

noncomputable def extremeNamedLabel (p : PR 3) {D : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (hD : ∀ (n : Nat) C,D[n]?=some C → C=extremePoly)
    (h : PositiveTyped D [] t A)
    (xs : List Nat) (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) :
    Buchholz.Term :=
  readerConventionalLabel p t simpleBank simpleBankScoped _ 0 (truthHistory _ _) rfl (extremeNamedHistory p bank hD h) xs hx

theorem extremeNamedLabelStrict (p : PR 3) {D : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (hD : ∀ (n : Nat) C,D[n]?=some C → C=extremePoly)
    (h : PositiveTyped D [] t A) (xs : List Nat) (n : Nat)
    (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs)
    (hy : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) (xs++[n])) :
    Buchholz.LT (extremeNamedLabel p bank hD h (xs++[n]) hy) (extremeNamedLabel p bank hD h xs hx) :=
  readerConventionalLabelStrict p t simpleBank simpleBankScoped _ 0 (truthHistory _ _) rfl (extremeNamedHistory p bank hD h) xs n hx hy

#print axioms extremeNamedConfig
#print axioms extremeNamedHistory
#print axioms extremeNamedLabelStrict

#print axioms namedConfig
end ParameterFreeReaders.Buchholz.ID.Candidates
