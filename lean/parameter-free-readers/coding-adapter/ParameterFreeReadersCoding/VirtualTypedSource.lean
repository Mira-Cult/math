import ParameterFreeReadersCoding.VirtualAnalyticSource
import ParameterFreeReadersCoding.AnalyticTypedCompiler
set_option autoImplicit false
namespace ParameterFreeReaders
open Aperture.Bridge Aperture.KB Numeric Buchholz.ID
open Buchholz.ID.Candidates
open Buchholz.ID.ND (compressedHistoryOperator)

namespace NamedCompilation
noncomputable def compressedAnalyticSource {t a} (c : NamedCompilation t a) (p : PR 3) :
    StandardProof (virtualCompressedBank c.acyclic p t) (runtimeTruth (augmentedHistoryPR p t) p)
      [.row 0 (.num 0) true] :=
  virtualNamedHistory p c.acyclic c.positive

noncomputable def compressedAnalyticLabel {t a} (c : NamedCompilation t a) (p : PR 3)
    (xs : List Nat) (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) : Buchholz.Term :=
  virtualNamedLabel p c.acyclic c.positive xs hx

theorem compressedAnalyticLabelStrict {t a} (c : NamedCompilation t a) (p : PR 3)
    (xs : List Nat) (n : Nat) (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs)
    (hy : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) (xs++[n])) :
    Buchholz.LT (c.compressedAnalyticLabel p (xs++[n]) hy) (c.compressedAnalyticLabel p xs hx) :=
  virtualNamedLabelStrict p c.acyclic c.positive xs n hx hy

theorem compressedAnalyticLabelLegal {t a} (c : NamedCompilation t a) (p : PR 3)
    (xs : List Nat) (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) :
    let v:=c.compressedAnalyticLabel p xs hx
    let d:=c.compressedAnalyticSource p
    Buchholz.Legal v ∧ Buchholz.LT v (Buchholz.D 1 .zero) ∧
      Buchholz.LT v (Buchholz.D 0 (Buchholz.B (1+c.bank.length) (3+d.compileClosed.degree))) := by
  have d:=readerConventionalLabelLegal p t (virtualCompressedBank c.acyclic p t)
    (virtualCompressedScoped c.acyclic p t) _ 0 (truthHistory _ _) (compressedHistoryOperator _ _ _ _)
    (c.compressedAnalyticSource p) xs hx
  rw [virtualCompressedLength] at d
  exact d
end NamedCompilation

noncomputable def Typed.compressedAnalyticSource {t a} (h : Typed [] t a) (p : PR 3) :
    StandardProof (virtualCompressedBank h.analyticCompilation.acyclic p t) (runtimeTruth (augmentedHistoryPR p t) p)
      [.row 0 (.num 0) true] :=
  h.analyticCompilation.compressedAnalyticSource p

noncomputable def LevelTyped.compressedAnalyticSource {m t a} (h : LevelTyped m [] t a) (p : PR 3) :
    StandardProof (virtualCompressedBank h.analyticCompilation.val.acyclic p t) (runtimeTruth (augmentedHistoryPR p t) p)
      [.row 0 (.num 0) true] :=
  h.analyticCompilation.val.compressedAnalyticSource p

#print axioms NamedCompilation.compressedAnalyticLabelLegal
#print axioms Typed.compressedAnalyticSource
#print axioms LevelTyped.compressedAnalyticSource
end ParameterFreeReaders
