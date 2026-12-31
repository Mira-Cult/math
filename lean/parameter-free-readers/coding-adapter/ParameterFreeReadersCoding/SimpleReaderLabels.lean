import ParameterFreeReadersCoding.SimpleReaderConfig
import ParameterFreeReadersCoding.HistoryTopSource
import ParameterFreeReadersCoding.ReaderConventionalLabels
set_option autoImplicit false
set_option maxRecDepth 512
set_option maxHeartbeats 300000
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.KB ParameterFreeReaders.Numeric
open _root_.ParameterFreeReaders.Buchholz.ID.ND (accessibilityOperatorAt historyTopFromConfig)
/-- Concrete finite bank: augmented history accessibility, numerical
accessibility, and actual configuration accessibility. No candidate is
postulated; the source proof above constructs its finite derivation. -/
def simpleBank : Bank where
  operators := [accessibilityOperatorAt 0 0,accessibilityOperatorAt 1 ltSymbol,configOperator 2 stepSymbol]
  positive := by
    intro i A h
    cases i with
    | zero=>have e : A=accessibilityOperatorAt 0 0 := (Option.some.inj h).symm; subst A; simp [accessibilityOperatorAt,Formula.pos]
    | succ i=>cases i with
      | zero=>have e : A=accessibilityOperatorAt 1 ltSymbol := (Option.some.inj h).symm; subst A; simp [accessibilityOperatorAt,Formula.pos]
      | succ i=>cases i with
        | zero=>have e : A=configOperator 2 stepSymbol := (Option.some.inj h).symm; subst A; exact configOperatorPositive _ _
        | succ i=>simp at h

theorem simpleBankScoped : simpleBank.scoped := by
  intro i A h
  cases i with
  | zero=>have e : A=accessibilityOperatorAt 0 0 := (Option.some.inj h).symm; subst A; simp [accessibilityOperatorAt,Formula.free,NTerm.free,bindFree]
  | succ i=>cases i with
    | zero=>have e : A=accessibilityOperatorAt 1 ltSymbol := (Option.some.inj h).symm; subst A; simp [accessibilityOperatorAt,Formula.free,NTerm.free,bindFree]
    | succ i=>cases i with
      | zero=>have e : A=configOperator 2 stepSymbol := (Option.some.inj h).symm; subst A; simp [configOperator,Formula.free,NTerm.free,bindFree]
      | succ i=>simp [simpleBank] at h

/-- The original augmented KB history top has an actual ordinary ID
proof for every accepted simply typed reader in this fragment. -/
def SimpleTyped.historySource (p : PR 3) {t : ParameterFreeReaders.Term} {A : SimpleTy} (d : SimpleTyped [] t A) :
    StandardProof simpleBank (runtimeTruth (augmentedHistoryPR p t) p) [.row 0 (.num 0) true] :=
  historyTopFromConfig (runtimeParity _ _) p t (truthHistory _ _) 2 1 ltSymbol eqSymbol stepSymbol
    (truthLt _ _) (truthEq _ _) (truthStep _ _) rfl (by decide) rfl (by decide) rfl (by decide)
    (d.configSource _ p 2 rfl (by decide))

/-- Actual literal conventional ordinal label, not an ambient
nonconstructive rank. -/
def SimpleTyped.label (p : PR 3) {t : ParameterFreeReaders.Term} {A : SimpleTy} (d : SimpleTyped [] t A)
    (xs : List Nat) (h : ParameterFreeReaders.History.Legal (ParameterFreeReaders.LabelStep (dispatch p)) (.eval t [] .done) xs) :
    ParameterFreeReaders.Buchholz.Term :=
  readerConventionalLabel p t simpleBank simpleBankScoped _ 0 (truthHistory _ _) rfl (d.historySource p) xs h

theorem SimpleTyped.labelStrict (p : PR 3) {t : ParameterFreeReaders.Term} {A : SimpleTy} (d : SimpleTyped [] t A)
    (xs : List Nat) (n : Nat) (h : ParameterFreeReaders.History.Legal (ParameterFreeReaders.LabelStep (dispatch p)) (.eval t [] .done) xs)
    (h' : ParameterFreeReaders.History.Legal (ParameterFreeReaders.LabelStep (dispatch p)) (.eval t [] .done) (xs++[n])) :
    ParameterFreeReaders.Buchholz.LT (d.label p (xs++[n]) h') (d.label p xs h) :=
  readerConventionalLabelStrict p t simpleBank simpleBankScoped _ 0 (truthHistory _ _) rfl (d.historySource p) xs n h h'

theorem SimpleTyped.labelLegal (p : PR 3) {t : ParameterFreeReaders.Term} {A : SimpleTy} (d : SimpleTyped [] t A)
    (xs : List Nat) (h : ParameterFreeReaders.History.Legal (ParameterFreeReaders.LabelStep (dispatch p)) (.eval t [] .done) xs) :
    let a:=d.label p xs h
    ParameterFreeReaders.Buchholz.Legal a ∧ ParameterFreeReaders.Buchholz.LT a (ParameterFreeReaders.Buchholz.D 1 .zero) ∧
    ParameterFreeReaders.Buchholz.LT a (ParameterFreeReaders.Buchholz.D 0 (ParameterFreeReaders.Buchholz.B simpleBank.operators.length (3+(d.historySource p).compileClosed.degree))) :=
  readerConventionalLabelLegal p t simpleBank simpleBankScoped _ 0 (truthHistory _ _) rfl (d.historySource p) xs h
#print axioms SimpleTyped.labelStrict
#print axioms SimpleTyped.labelLegal
#print axioms SimpleTyped.historySource
#print axioms SimpleTyped.label
end ParameterFreeReaders.Buchholz.ID.Candidates
