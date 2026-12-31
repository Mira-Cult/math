import ParameterFreeReadersCoding.GroundCompressed
set_option autoImplicit false
set_option maxRecDepth 512
set_option maxHeartbeats 300000
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB Numeric
open _root_.ParameterFreeReaders.Buchholz.ID.ND (compressedBank compressedBankScoped compressedHistoryOperator)

def groundCompressedLabel (p : PR 3) {t : ParameterFreeReaders.Term}
    (d : SimpleTyped [] t .nat) (hg : GroundTyped t)
    (xs : List Nat) (h : ParameterFreeReaders.History.Legal (ParameterFreeReaders.LabelStep (dispatch p)) (.eval t [] .done) xs) :
    ParameterFreeReaders.Buchholz.Term :=
  readerConventionalLabel p t (compressedBank simpleBank p t eqSymbol)
    (compressedBankScoped _ _ _ _ simpleBankScoped) _ 0 (truthHistory _ _) rfl (groundCompressedHistory p d hg) xs h

theorem groundCompressedLabelStrict (p : PR 3) {t : ParameterFreeReaders.Term}
    (d : SimpleTyped [] t .nat) (hg : GroundTyped t)
    (xs : List Nat) (n : Nat)
    (h : ParameterFreeReaders.History.Legal (ParameterFreeReaders.LabelStep (dispatch p)) (.eval t [] .done) xs)
    (h' : ParameterFreeReaders.History.Legal (ParameterFreeReaders.LabelStep (dispatch p)) (.eval t [] .done) (xs++[n])) :
    ParameterFreeReaders.Buchholz.LT (groundCompressedLabel p d hg (xs++[n]) h')
      (groundCompressedLabel p d hg xs h) :=
  readerConventionalLabelStrict p t (compressedBank simpleBank p t eqSymbol)
    (compressedBankScoped _ _ _ _ simpleBankScoped) _ 0 (truthHistory _ _) rfl (groundCompressedHistory p d hg) xs n h h'

theorem groundCompressedLabelLegal (p : PR 3) {t : ParameterFreeReaders.Term}
    (d : SimpleTyped [] t .nat) (hg : GroundTyped t)
    (xs : List Nat) (h : ParameterFreeReaders.History.Legal (ParameterFreeReaders.LabelStep (dispatch p)) (.eval t [] .done) xs) :
    let a:=groundCompressedLabel p d hg xs h
    ParameterFreeReaders.Buchholz.Legal a ∧ ParameterFreeReaders.Buchholz.LT a (ParameterFreeReaders.Buchholz.D 1 .zero) ∧
    ParameterFreeReaders.Buchholz.LT a (ParameterFreeReaders.Buchholz.D 0 (ParameterFreeReaders.Buchholz.B 1 (3+(groundCompressedHistory p d hg).compileClosed.degree))) := by
  have hL := readerConventionalLabelLegal p t (compressedBank simpleBank p t eqSymbol)
    (compressedBankScoped _ _ _ _ simpleBankScoped) _ 0 (truthHistory _ _) rfl (groundCompressedHistory p d hg) xs h
  exact hL

#print axioms groundCompressedLabelStrict
#print axioms groundCompressedLabelLegal
end ParameterFreeReaders.Buchholz.ID.Candidates
