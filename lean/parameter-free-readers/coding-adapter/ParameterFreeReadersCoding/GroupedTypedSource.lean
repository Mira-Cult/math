import ParameterFreeReadersCoding.GroupedAnalyticPlan
set_option autoImplicit false
namespace ParameterFreeReaders
open Aperture.Bridge Aperture.KB Numeric Buchholz.ID Buchholz.ID.Candidates
open Buchholz.ID.ND (accessibilityOperatorAt)

namespace NamedCompilation
/-- Actual ordinary finite-ID source proof at dependency level m+1:
all aliases of the same positive level share one disjoint tagged row,
with the original history retained at level zero. -/
noncomputable def groupedAnalyticSource {t a} (c : NamedCompilation t a) (p : PR 3)
    (m : Nat) (hm : ∀ A∈c.roster,A.level≤m) :
    StandardProof ((namedGroupPlan c p m hm).bank eqSymbol)
      (runtimeTruth (augmentedHistoryPR p t) p) [.row 0 (.num 0) true] :=
  (namedGroupPlan c p m hm).transport (runtimeParity _ _) eqSymbol (truthEq _ _)
    (c.compressedAnalyticSource p)

theorem groupedAnalyticBankLength {t a} (c : NamedCompilation t a) (p : PR 3)
    (m : Nat) (hm : ∀ A∈c.roster,A.level≤m) :
    ((namedGroupPlan c p m hm).bank eqSymbol).operators.length=m+1 :=
  (namedGroupPlan c p m hm).bankLength _

theorem groupedAnalyticHistoryOp {t a} (c : NamedCompilation t a) (p : PR 3)
    (m : Nat) (hm : ∀ A∈c.roster,A.level≤m) :
    ((namedGroupPlan c p m hm).bank eqSymbol).operator 0=accessibilityOperatorAt 0 0 := by
  rw [(namedGroupPlan c p m hm).bankOperator eqSymbol 0 (by omega)]
  rfl

noncomputable def groupedAnalyticLabel {t a} (c : NamedCompilation t a) (p : PR 3)
    (m : Nat) (hm : ∀ A∈c.roster,A.level≤m)
    (xs : List Nat) (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) : Buchholz.Term :=
  readerConventionalLabel p t ((namedGroupPlan c p m hm).bank eqSymbol)
    ((namedGroupPlan c p m hm).bankScoped eqSymbol) _ 0
    (truthHistory _ _) (c.groupedAnalyticHistoryOp p m hm) (c.groupedAnalyticSource p m hm) xs hx

theorem groupedAnalyticLabelStrict {t a} (c : NamedCompilation t a) (p : PR 3)
    (m : Nat) (hm : ∀ A∈c.roster,A.level≤m)
    (xs : List Nat) (n : Nat) (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs)
    (hy : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) (xs++[n])) :
    Buchholz.LT (c.groupedAnalyticLabel p m hm (xs++[n]) hy) (c.groupedAnalyticLabel p m hm xs hx) :=
  readerConventionalLabelStrict p t ((namedGroupPlan c p m hm).bank eqSymbol)
    ((namedGroupPlan c p m hm).bankScoped eqSymbol) _ 0
    (truthHistory _ _) (c.groupedAnalyticHistoryOp p m hm) (c.groupedAnalyticSource p m hm) xs n hx hy

theorem groupedAnalyticLabelLegal {t a} (c : NamedCompilation t a) (p : PR 3)
    (m : Nat) (hm : ∀ A∈c.roster,A.level≤m)
    (xs : List Nat) (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) :
    let v:=c.groupedAnalyticLabel p m hm xs hx
    let d:=c.groupedAnalyticSource p m hm
    Buchholz.Legal v ∧ Buchholz.LT v (Buchholz.D 1 .zero) ∧
      Buchholz.LT v (Buchholz.D 0 (Buchholz.B (m+1) (3+d.compileClosed.degree))) := by
  have d:=readerConventionalLabelLegal p t ((namedGroupPlan c p m hm).bank eqSymbol)
    ((namedGroupPlan c p m hm).bankScoped eqSymbol) _ 0
    (truthHistory _ _) (c.groupedAnalyticHistoryOp p m hm) (c.groupedAnalyticSource p m hm) xs hx
  rw [c.groupedAnalyticBankLength p m hm] at d
  exact d
end NamedCompilation

noncomputable def LevelTyped.groupedAnalyticSource {m t a} (h : LevelTyped m [] t a) (p : PR 3) :
    StandardProof ((namedGroupPlan h.analyticCompilation.val p m h.analyticCompilation.property).bank eqSymbol)
      (runtimeTruth (augmentedHistoryPR p t) p) [.row 0 (.num 0) true] :=
  h.analyticCompilation.val.groupedAnalyticSource p m h.analyticCompilation.property

noncomputable def LevelTyped.groupedAnalyticLabel {m t a} (h : LevelTyped m [] t a) (p : PR 3)
    (xs : List Nat) (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) : Buchholz.Term :=
  h.analyticCompilation.val.groupedAnalyticLabel p m h.analyticCompilation.property xs hx

theorem LevelTyped.groupedAnalyticLabelStrict {m t a} (h : LevelTyped m [] t a) (p : PR 3)
    (xs : List Nat) (n : Nat) (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs)
    (hy : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) (xs++[n])) :
    Buchholz.LT (h.groupedAnalyticLabel p (xs++[n]) hy) (h.groupedAnalyticLabel p xs hx) :=
  h.analyticCompilation.val.groupedAnalyticLabelStrict p m h.analyticCompilation.property xs n hx hy

#print axioms LevelTyped.groupedAnalyticSource
#print axioms NamedCompilation.groupedAnalyticLabelLegal
#print axioms LevelTyped.groupedAnalyticLabelStrict
end ParameterFreeReaders
