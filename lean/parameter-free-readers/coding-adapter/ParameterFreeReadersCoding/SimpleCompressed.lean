import ParameterFreeReadersCoding.ProofSafetySimpleCompiler
import ParameterFreeReadersCoding.ProofSafetyRecEval
import ParameterFreeReadersCoding.GroundCompressedLabel
set_option autoImplicit false
set_option maxRecDepth 512
set_option maxHeartbeats 300000
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB Numeric
open _root_.ParameterFreeReaders.Buchholz.ID.ND (compressedBank compressedHistoryTop compressedBankScoped)
theorem recSupport (B : Bank) : RecSupport B := fun _ _ _ _ _ _ _ _ _ _ _ _=>recFundamentalCore_safe _ _ _ _ _ _ _ _ _ _ _ _

/-- The exact source derivation itself has no leastness leaves. This is
stronger than excluding only the virtual configuration row. -/
theorem SimpleTyped.configSource_noLeast {B : Bank} (history : PR 2) (p : PR 3) (i : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    {t : ParameterFreeReaders.Term} {A : SimpleTy} (d : SimpleTyped [] t A) (allow : Nat→Bool) :
    (d.configSource history p i hB hi).leastAllowed allow=true :=
  d.configSource_safe (recSupport B) history p i hB hi allow

/-- Every closed original simply typed reader (including binary PR
dispatch and arbitrary typed Rec) has an actual one-row ordinary ID
derivation of the augmented KB history top. -/
def SimpleTyped.compressedHistory (p : PR 3) {t : ParameterFreeReaders.Term} {A : SimpleTy}
    (d : SimpleTyped [] t A) :
    StandardProof (compressedBank simpleBank p t eqSymbol) (runtimeTruth (augmentedHistoryPR p t) p) [.row 0 (.num 0) true] :=
  compressedHistoryTop simpleBank (runtimeParity _ _) p t (truthHistory _ _) ltSymbol eqSymbol stepSymbol
    (truthLt _ _) (truthEq _ _) (truthStep _ _) (by decide) rfl rfl rfl
    (d.configSource _ p 2 rfl (by decide))
    (d.configSource_noLeast _ p 2 rfl (by decide) _)

def SimpleTyped.compressedLabel (p : PR 3) {t : ParameterFreeReaders.Term} {A : SimpleTy}
    (d : SimpleTyped [] t A)
    (xs : List Nat) (h : ParameterFreeReaders.History.Legal (ParameterFreeReaders.LabelStep (dispatch p)) (.eval t [] .done) xs) :
    ParameterFreeReaders.Buchholz.Term :=
  readerConventionalLabel p t (compressedBank simpleBank p t eqSymbol)
    (compressedBankScoped _ _ _ _ simpleBankScoped) _ 0 (truthHistory _ _) rfl (d.compressedHistory p) xs h

theorem SimpleTyped.compressedLabelStrict (p : PR 3) {t : ParameterFreeReaders.Term} {A : SimpleTy}
    (d : SimpleTyped [] t A) (xs : List Nat) (n : Nat)
    (h : ParameterFreeReaders.History.Legal (ParameterFreeReaders.LabelStep (dispatch p)) (.eval t [] .done) xs)
    (h' : ParameterFreeReaders.History.Legal (ParameterFreeReaders.LabelStep (dispatch p)) (.eval t [] .done) (xs++[n])) :
    ParameterFreeReaders.Buchholz.LT (d.compressedLabel p (xs++[n]) h') (d.compressedLabel p xs h) :=
  readerConventionalLabelStrict p t (compressedBank simpleBank p t eqSymbol)
    (compressedBankScoped _ _ _ _ simpleBankScoped) _ 0 (truthHistory _ _) rfl (d.compressedHistory p) xs n h h'

theorem SimpleTyped.compressedLabelLegal (p : PR 3) {t : ParameterFreeReaders.Term} {A : SimpleTy}
    (d : SimpleTyped [] t A) (xs : List Nat)
    (h : ParameterFreeReaders.History.Legal (ParameterFreeReaders.LabelStep (dispatch p)) (.eval t [] .done) xs) :
    let a:=d.compressedLabel p xs h
    ParameterFreeReaders.Buchholz.Legal a ∧ ParameterFreeReaders.Buchholz.LT a (ParameterFreeReaders.Buchholz.D 1 .zero) ∧
    ParameterFreeReaders.Buchholz.LT a (ParameterFreeReaders.Buchholz.D 0 (ParameterFreeReaders.Buchholz.B 1 (3+(d.compressedHistory p).compileClosed.degree))) :=
  readerConventionalLabelLegal p t (compressedBank simpleBank p t eqSymbol)
    (compressedBankScoped _ _ _ _ simpleBankScoped) _ 0 (truthHistory _ _) rfl (d.compressedHistory p) xs h

#print axioms SimpleTyped.configSource_noLeast
#print axioms SimpleTyped.compressedHistory
#print axioms SimpleTyped.compressedLabelStrict
#print axioms SimpleTyped.compressedLabelLegal
end ParameterFreeReaders.Buchholz.ID.Candidates
