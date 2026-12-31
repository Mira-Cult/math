import ParameterFreeReadersCoding.WitnessedPositive
import ParameterFreeReadersCoding.SimpleReaderLabels
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.KB ParameterFreeReaders Numeric
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp theoremIn allElim impElim orRight)
open _root_.ParameterFreeReaders.Buchholz.ID.ND (historyTopFromConfig)
variable {B : Bank}

def terminalWitnessed (history : PR 2) (p : PR 3) (i : Nat) (A : NamedTy)
    (names ρ : Nat→Formula) (W : WitnessData)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p) []
      (structuredGood (codedRuntimeSymbols i) A names ρ (.num (pack [0])) W) :=
  structuredGoodIntro _ _ _ _ _ _ [] (orRight (theoremIn (terminalDone history p i hB hi (.var 0))))

/-- Close any actual witnessed source schema at its original closed
runtime configuration. Works also with named aliases once their
fold/unfold schemas are installed. -/
def WitnessedSource.config (history : PR 2) (p : PR 3) (i : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    {t : ParameterFreeReaders.Term} {A : NamedTy}
    (d : WitnessedSource B (runtimeTruth history p) (codedRuntimeSymbols i) [] (termCode t) A)
    (names ρ : Nat→Formula) :
    StandardProof B (runtimeTruth history p) [.row i (.num (configCode (.eval t [] .done))) true] := by
  let s:=codedRuntimeSymbols i
  let G:=structuredGood s A names ρ (.num (pack [0])) .dummy
  have h:=d names ρ (.num 0) (.num (pack [0])) .dummy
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

/-- Actual ordinary ID source proof for every accepted alias-free
positive reader. The Prop-valued acceptance certificate yields
Nonempty finite proof data by typing induction; the chosen proof
witness uses no axiom of ordinary ID other than its actual rules. -/
noncomputable def aliasFreeConfig (history : PR 2) (p : PR 3) (i : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    {t : ParameterFreeReaders.Term} {A : NamedTy} (h : PositiveTyped [] [] t A) :
    StandardProof B (runtimeTruth history p) [.row i (.num (configCode (.eval t [] .done))) true] :=
  (Classical.choice (aliasFreeSource history p i hB hi h (by simp))).config history p i hB hi
    (fun _=>.arith eqSymbol [.var 0,.var 0] true) (fun _=>.arith eqSymbol [.var 0,.var 0] true)

noncomputable def aliasFreeHistory (p : PR 3) {t : ParameterFreeReaders.Term} {A : NamedTy}
    (h : PositiveTyped [] [] t A) :
    StandardProof simpleBank (runtimeTruth (augmentedHistoryPR p t) p) [.row 0 (.num 0) true] :=
  historyTopFromConfig (runtimeParity _ _) p t (truthHistory _ _) 2 1 ltSymbol eqSymbol stepSymbol
    (truthLt _ _) (truthEq _ _) (truthStep _ _) rfl (by decide) rfl (by decide) rfl (by decide)
    (aliasFreeConfig _ p 2 rfl (by decide) h)

noncomputable def aliasFreeLabel (p : PR 3) {t : ParameterFreeReaders.Term} {A : NamedTy}
    (h : PositiveTyped [] [] t A)
    (xs : List Nat) (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) :
    Buchholz.Term :=
  readerConventionalLabel p t simpleBank simpleBankScoped _ 0 (truthHistory _ _) rfl (aliasFreeHistory p h) xs hx

theorem aliasFreeLabelStrict (p : PR 3) {t : ParameterFreeReaders.Term} {A : NamedTy}
    (h : PositiveTyped [] [] t A) (xs : List Nat) (n : Nat)
    (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs)
    (hy : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) (xs++[n])) :
    Buchholz.LT (aliasFreeLabel p h (xs++[n]) hy) (aliasFreeLabel p h xs hx) :=
  readerConventionalLabelStrict p t simpleBank simpleBankScoped _ 0 (truthHistory _ _) rfl (aliasFreeHistory p h) xs n hx hy

theorem aliasFreeLabelLegal (p : PR 3) {t : ParameterFreeReaders.Term} {A : NamedTy}
    (h : PositiveTyped [] [] t A) (xs : List Nat)
    (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) :
    let a:=aliasFreeLabel p h xs hx
    Buchholz.Legal a ∧ Buchholz.LT a (Buchholz.D 1 .zero) ∧
    Buchholz.LT a (Buchholz.D 0 (Buchholz.B simpleBank.operators.length (3+(aliasFreeHistory p h).compileClosed.degree))) :=
  readerConventionalLabelLegal p t simpleBank simpleBankScoped _ 0 (truthHistory _ _) rfl (aliasFreeHistory p h) xs hx

#print axioms WitnessedSource.config
#print axioms aliasFreeConfig
#print axioms aliasFreeHistory
#print axioms aliasFreeLabelStrict
#print axioms aliasFreeLabelLegal
end ParameterFreeReaders.Buchholz.ID.Candidates
