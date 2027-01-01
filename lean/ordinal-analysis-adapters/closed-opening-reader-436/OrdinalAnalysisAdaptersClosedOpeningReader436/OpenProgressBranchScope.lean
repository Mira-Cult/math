import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressDefinableScope
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressBranchTruth

/-! The actual backward witness uses only the finitely many declared
rows; unconstrained row names outside the bank are not silently
included in the arithmetical definable-set domain. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open PRSource Aperture.Bridge Aperture.PRA UniformHenkin
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel
open scoped Aperture.PRA.Packed
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressBranchScope : Ops M := modelOps parity s
local instance instModelOpenProgressBranchScope : Model M := modelPRA parity s
open Seed.Definable Seed.DefScope

namespace ModelExpr
variable {parity s}
theorem scopedRevalue {n m : Nat} (t : ModelExpr parity s n) (f : (Fin n→M)→M)
    (he : t.value=f) (h : t.Scoped m) : (revalue parity s t f he).Scoped m := by
  unfold Scoped
  rw [revalueFormula]
  exact h

theorem scopedSlot {n m : Nat} (j w : ModelExpr parity s n) (hj : j.Scoped m) (hw : w.Scoped m) :
    (slotTerm parity s j w).Scoped m := by
  unfold slotTerm
  apply scopedRevalue
  exact scopedTwo (parity:=parity) (s:=s) (n:=n) (m:=m) ND.pathLookupPR w j hw hj

theorem scopedWidth {n m : Nat} (w : ModelExpr parity s n) (hw : w.Scoped m) :
    (widthTerm parity s w).Scoped m := scopedOne (parity:=parity) (s:=s) (n:=n) (m:=m) widthCode w hw
end ModelExpr

theorem leastChildDefLower {m : Nat} (C : M→M→Prop)
    (d : s.Definable ES HE (fun xs : Fin 2→M=>C (xs 0) (xs 1)))
    (hd : d.formula.lower m) : (leastChildDef parity s C d).formula.lower m := by
  unfold leastChildDef
  apply (lowerCongr _ _).2
  apply (lowerConj _ _).2
  refine ⟨hd,?_⟩
  apply (lowerAll _).2
  apply (lowerDisj _ _).2
  constructor
  · apply (lowerNeg _).2
    exact ModelExpr.lowerLt _ _ (ModelExpr.scopedArg _) (ModelExpr.scopedArg _)
  · apply (lowerNeg _).2
    exact ModelExpr.lowerBinary _ _ _ (ModelExpr.scopedArg _) (ModelExpr.scopedArg _) hd

theorem pathOKDefLower {m : Nat} (C : M→M→Prop) (O : M→Prop)
    (dc : s.Definable ES HE (fun xs : Fin 2→M=>C (xs 0) (xs 1)))
    (dO : s.Definable ES HE (fun xs : Fin 1→M=>O (xs 0))) (root : M)
    (hc : dc.formula.lower m) (ho : dO.formula.lower m) :
    (pathOKDef parity s C O dc dO root).formula.lower m := by
  unfold pathOKDef
  apply (lowerCongr _ _).2
  apply (lowerConj _ _).2
  constructor
  · exact ModelExpr.lowerEq _ _ (ModelExpr.scopedWidth _ (ModelExpr.scopedArg _))
      (ModelExpr.scopedSucc _ (ModelExpr.scopedArg _))
  · apply (lowerConj _ _).2
    constructor
    · exact ModelExpr.lowerEq _ _ (ModelExpr.scopedSlot _ _ (ModelExpr.scopedParam _) (ModelExpr.scopedArg _))
        (ModelExpr.scopedParam _)
    · apply (lowerConj _ _).2
      constructor
      · apply (lowerAll _).2
        apply (lowerDisj _ _).2
        constructor
        · apply (lowerNeg _).2
          exact ModelExpr.lowerLe _ _ (ModelExpr.scopedArg _) (ModelExpr.scopedArg _)
        · exact ModelExpr.lowerUnary _ _ (ModelExpr.scopedSlot _ _ (ModelExpr.scopedArg _) (ModelExpr.scopedArg _)) ho
      · apply (lowerAll _).2
        apply (lowerDisj _ _).2
        constructor
        · apply (lowerNeg _).2
          exact ModelExpr.lowerLt _ _ (ModelExpr.scopedArg _) (ModelExpr.scopedArg _)
        · exact ModelExpr.lowerBinary _ _ _
            (ModelExpr.scopedSlot _ _ (ModelExpr.scopedSucc _ (ModelExpr.scopedArg _)) (ModelExpr.scopedArg _))
            (ModelExpr.scopedSlot _ _ (ModelExpr.scopedArg _) (ModelExpr.scopedArg _))
            (leastChildDefLower parity s C dc hc)

theorem endpointDefLower {m : Nat} (C : M→M→Prop) (O : M→Prop)
    (dc : s.Definable ES HE (fun xs : Fin 2→M=>C (xs 0) (xs 1)))
    (dO : s.Definable ES HE (fun xs : Fin 1→M=>O (xs 0))) (root : M)
    (hc : dc.formula.lower m) (ho : dO.formula.lower m) :
    (pathEndpointDef parity s C O dc dO root).formula.lower m := by
  unfold pathEndpointDef
  apply (lowerCongr _ _).2
  apply (lowerEx _).2
  apply (lowerConj _ _).2
  exact ⟨(lowerReindex _ _).2 (pathOKDefLower parity s C O dc dO root hc ho),
    ModelExpr.lowerEq _ _ (ModelExpr.scopedSlot _ _ (ModelExpr.scopedArg _) (ModelExpr.scopedArg _)) (ModelExpr.scopedArg _)⟩

end

section Native
noncomputable section
open Seed.Definable Seed.DefScope
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool}
variable (n d m : Nat) (parity : GraphParity base)
variable (s : Seed (nativeBank n d m) (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressBranchScope2 : Ops M := modelOps parity s
local instance instModelOpenProgressBranchScope2 : Model M := modelPRA parity s

namespace ModelExpr
variable {n d m parity s}
theorem scopedWord {k r : Nat} (a : ModelExpr parity s k) (h : a.Scoped r) :
    a.wordTerm.Scoped r := scopedOne _ _ (scopedOne _ _ h)
end ModelExpr

theorem outsideDefLower (i : Nat) (hi : i<m) :
    (outsideDef n d m parity s i).formula.lower m := hi

theorem outsideChildDefLower (i : Nat) (hi : i<m) :
    (outsideChildDef n d m parity s i).formula.lower m := by
  unfold outsideChildDef
  apply (lowerCongr _ _).2
  apply (lowerConj _ _).2
  refine ⟨?_,(lowerReindex _ _).2 (outsideDefLower n d m parity s i hi)⟩
  change (childFormula n d i).lower m
  exact Formula.lower_mono _ (Nat.le_of_lt hi) (Skolem.bankChildLower i 1 _ (layerTestsLower n d i))

theorem branchEndpointDefLower (i j : Nat) (z : M) (hi : i<m) :
    (branchEndpointDef n d m parity s i j z).formula.lower m :=
  endpointDefLower parity s _ _ _ _ _
    (outsideChildDefLower n d m parity s i hi) (outsideDefLower n d m parity s i hi)

theorem branchAssignmentDefLower (i j : Nat) (z : M) (hi : i<m) :
    (branchAssignmentDef n d m parity s i j z).formula.lower m := by
  unfold branchAssignmentDef
  apply (lowerCongr _ _).2
  apply (lowerEx _).2
  apply (lowerConj _ _).2
  exact ⟨ModelExpr.lowerBinary _ _ _
      (ModelExpr.scopedSucc _ (ModelExpr.scopedArg _)) (ModelExpr.scopedArg _)
      (branchEndpointDefLower n d m parity s i j z hi),
    ModelExpr.lowerEq _ _ (ModelExpr.scopedSlot _ _ (ModelExpr.scopedArg _)
      (ModelExpr.scopedWord _ (ModelExpr.scopedArg _))) (ModelExpr.scopedArg _)⟩

theorem branchOracleDefLower (i : Nat) (hi : i<m) (j : Nat) (z : M)
    (hroot : outside n d m parity s i (branchRoot n d m parity s j z)) :
    (branchOracleDef n d m parity s i hi j z hroot).formula.lower m := by
  unfold branchOracleDef
  apply (lowerCongr _ _).2
  exact ModelExpr.lowerBinary _ _ _
    (ModelExpr.scopedTwo _ _ _ (ModelExpr.scopedParam _) (ModelExpr.scopedArg _))
    (ModelExpr.scopedParam _) (branchAssignmentDefLower n d m parity s i j z hi)

#print axioms branchOracleDefLower
end
end Native
end ParameterFreeReaders.Buchholz.ID.OpenProgress
