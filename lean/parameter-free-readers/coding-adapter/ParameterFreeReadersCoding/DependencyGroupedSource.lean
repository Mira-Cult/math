import ParameterFreeReadersCoding.ActualDependencyHeight
import ParameterFreeReadersCoding.GroupedTypedSource
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB Numeric
open _root_.ParameterFreeReaders.Buchholz.ID.ND (accessibilityOperatorAt)

noncomputable def dependencyGroupPlan {D : List NamedTy} (bank : Acyclic D)
    (p : PR 3) (t : ParameterFreeReaders.Term) : GroupPlan (virtualCompressedBank bank p t) (dependencyHeight D) :=
  depthGroupPlan bank p t (dependencyHeight D) (aliasDepth D) (actualDepthSchedule bank)

theorem dependencyGroupLength {D : List NamedTy} (bank : Acyclic D)
    (p : PR 3) (t : ParameterFreeReaders.Term) :
    ((dependencyGroupPlan bank p t).bank eqSymbol).operators.length=dependencyHeight D+1 :=
  (dependencyGroupPlan bank p t).bankLength _

theorem dependencyGroupHistoryOp {D : List NamedTy} (bank : Acyclic D)
    (p : PR 3) (t : ParameterFreeReaders.Term) :
    ((dependencyGroupPlan bank p t).bank eqSymbol).operator 0=accessibilityOperatorAt 0 0 := by
  rw [(dependencyGroupPlan bank p t).bankOperator eqSymbol 0 (by omega)]
  rfl

/-- The exact arbitrary mixed named reader uses h+1 ordinary
inductive rows, where h is the longest dependency chain, not the
number of declarations or an externally supplied upper bound. -/
noncomputable def dependencyNamedHistory (p : PR 3) {D : List NamedTy} {t : ParameterFreeReaders.Term}
    {A : NamedTy} (bank : Acyclic D) (h : PositiveTyped D [] t A) :
    StandardProof ((dependencyGroupPlan bank p t).bank eqSymbol)
      (runtimeTruth (augmentedHistoryPR p t) p) [.row 0 (.num 0) true] :=
  (dependencyGroupPlan bank p t).transport (runtimeParity _ _) eqSymbol (truthEq _ _)
    (virtualNamedHistory p bank h)

noncomputable def dependencyNamedLabel (p : PR 3) {D : List NamedTy} {t : ParameterFreeReaders.Term}
    {A : NamedTy} (bank : Acyclic D) (h : PositiveTyped D [] t A) (xs : List Nat)
    (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) : Buchholz.Term :=
  readerConventionalLabel p t ((dependencyGroupPlan bank p t).bank eqSymbol)
    ((dependencyGroupPlan bank p t).bankScoped eqSymbol) _ 0
    (truthHistory _ _) (dependencyGroupHistoryOp bank p t) (dependencyNamedHistory p bank h) xs hx

theorem dependencyNamedLabelStrict (p : PR 3) {D : List NamedTy} {t : ParameterFreeReaders.Term}
    {A : NamedTy} (bank : Acyclic D) (h : PositiveTyped D [] t A) (xs : List Nat) (n : Nat)
    (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs)
    (hy : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) (xs++[n])) :
    Buchholz.LT (dependencyNamedLabel p bank h (xs++[n]) hy) (dependencyNamedLabel p bank h xs hx) :=
  readerConventionalLabelStrict p t ((dependencyGroupPlan bank p t).bank eqSymbol)
    ((dependencyGroupPlan bank p t).bankScoped eqSymbol) _ 0
    (truthHistory _ _) (dependencyGroupHistoryOp bank p t) (dependencyNamedHistory p bank h) xs n hx hy

theorem dependencyNamedLabelLegal (p : PR 3) {D : List NamedTy} {t : ParameterFreeReaders.Term}
    {A : NamedTy} (bank : Acyclic D) (h : PositiveTyped D [] t A) (xs : List Nat)
    (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) :
    let v:=dependencyNamedLabel p bank h xs hx
    let d:=dependencyNamedHistory p bank h
    Buchholz.Legal v ∧ Buchholz.LT v (Buchholz.D 1 .zero) ∧
      Buchholz.LT v (Buchholz.D 0 (Buchholz.B (dependencyHeight D+1) (3+d.compileClosed.degree))) := by
  have d:=readerConventionalLabelLegal p t ((dependencyGroupPlan bank p t).bank eqSymbol)
    ((dependencyGroupPlan bank p t).bankScoped eqSymbol) _ 0
    (truthHistory _ _) (dependencyGroupHistoryOp bank p t) (dependencyNamedHistory p bank h) xs hx
  rw [dependencyGroupLength] at d
  exact d

#print axioms dependencyNamedHistory
#print axioms dependencyNamedLabelStrict
#print axioms dependencyNamedLabelLegal
end ParameterFreeReaders.Buchholz.ID.Candidates
