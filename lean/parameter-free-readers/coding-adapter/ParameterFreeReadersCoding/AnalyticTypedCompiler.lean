import ParameterFreeReadersCoding.AnalyticAliasBank
import ParameterFreeReaders.NamedCompilation
set_option autoImplicit false
namespace ParameterFreeReaders
open Aperture.Bridge Aperture.KB Numeric
open Buchholz.ID
open Buchholz.ID.Candidates
open Buchholz.ID.ND (accessibilityOperatorAt)

namespace NamedCompilation

/-- The exact original term is retained; only its finite type roster is
named. Every accepted canonical naming instance now has an actual
ordinary finite ID accessibility proof, without a supplied alias
dictionary. -/
noncomputable def analyticSource {t a} (c : NamedCompilation t a) (p : PR 3) :
    StandardProof (analyticBank c.acyclic) (runtimeTruth (augmentedHistoryPR p t) p) [.row 0 (.num 0) true] :=
  analyticAliasesHistory p c.acyclic c.positive

noncomputable def analyticLabel {t a} (c : NamedCompilation t a) (p : PR 3) (xs : List Nat)
    (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) : Buchholz.Term :=
  analyticAliasesLabel p c.acyclic c.positive xs hx

theorem analyticLabelStrict {t a} (c : NamedCompilation t a) (p : PR 3) (xs : List Nat) (n : Nat)
    (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs)
    (hy : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) (xs++[n])) :
    Buchholz.LT (c.analyticLabel p (xs++[n]) hy) (c.analyticLabel p xs hx) :=
  analyticAliasesLabelStrict p c.acyclic c.positive xs n hx hy

theorem analyticLabelLegal {t a} (c : NamedCompilation t a) (p : PR 3) (xs : List Nat)
    (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) :
    let v:=c.analyticLabel p xs hx
    let d:=c.analyticSource p
    Buchholz.Legal v ∧ Buchholz.LT v (Buchholz.D 1 .zero) ∧
    Buchholz.LT v (Buchholz.D 0 (Buchholz.B (3+c.bank.length) (3+d.compileClosed.degree))) := by
  have d:=readerConventionalLabelLegal p t (analyticBank c.acyclic) (analyticBankScoped c.acyclic) _ 0
    (truthHistory _ _) (analyticBankOld c.acyclic 0 (by decide)) (c.analyticSource p) xs hx
  rw [analyticBankLength] at d
  exact d

end NamedCompilation

noncomputable def Typed.analyticCompilation {t a} (h : Typed [] t a) : NamedCompilation t a :=
  Classical.choice h.namedCompilation

noncomputable def Typed.analyticSource {t a} (h : Typed [] t a) (p : PR 3) :
    StandardProof (analyticBank h.analyticCompilation.acyclic) (runtimeTruth (augmentedHistoryPR p t) p) [.row 0 (.num 0) true] :=
  h.analyticCompilation.analyticSource p

noncomputable def Typed.analyticLabel {t a} (h : Typed [] t a) (p : PR 3) (xs : List Nat)
    (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) : Buchholz.Term :=
  h.analyticCompilation.analyticLabel p xs hx

theorem Typed.analyticLabelStrict {t a} (h : Typed [] t a) (p : PR 3) (xs : List Nat) (n : Nat)
    (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs)
    (hy : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) (xs++[n])) :
    Buchholz.LT (h.analyticLabel p (xs++[n]) hy) (h.analyticLabel p xs hx) :=
  h.analyticCompilation.analyticLabelStrict p xs n hx hy

noncomputable def LevelTyped.analyticCompilation {m t a} (h : LevelTyped m [] t a) :
    {c : NamedCompilation t a // ∀ u∈c.roster,u.level≤m} :=
  Classical.choice h.namedCompilation

noncomputable def LevelTyped.analyticSource {m t a} (h : LevelTyped m [] t a) (p : PR 3) :
    StandardProof (analyticBank h.analyticCompilation.val.acyclic) (runtimeTruth (augmentedHistoryPR p t) p) [.row 0 (.num 0) true] :=
  h.analyticCompilation.val.analyticSource p

noncomputable def LevelTyped.analyticLabel {m t a} (h : LevelTyped m [] t a) (p : PR 3) (xs : List Nat)
    (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) : Buchholz.Term :=
  h.analyticCompilation.val.analyticLabel p xs hx

theorem LevelTyped.analyticLabelStrict {m t a} (h : LevelTyped m [] t a) (p : PR 3) (xs : List Nat) (n : Nat)
    (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs)
    (hy : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) (xs++[n])) :
    Buchholz.LT (h.analyticLabel p (xs++[n]) hy) (h.analyticLabel p xs hx) :=
  h.analyticCompilation.val.analyticLabelStrict p xs n hx hy

#print axioms NamedCompilation.analyticSource
#print axioms NamedCompilation.analyticLabelLegal
#print axioms Typed.analyticLabelStrict
#print axioms LevelTyped.analyticLabelStrict
end ParameterFreeReaders
