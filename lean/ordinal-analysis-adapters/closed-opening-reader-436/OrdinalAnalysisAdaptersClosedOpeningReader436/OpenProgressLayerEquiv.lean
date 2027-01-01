import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemReject
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressBranchTruth
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressTableRead
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open Aperture.Bridge Aperture.PRA UniformHenkin PRSource
open Aperture.Graded.Port.Numerical
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool}
variable (n d m : Nat) (parity : GraphParity base)
variable (s : Seed (nativeBank n d m) (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressLayerEquiv : Ops M := modelOps parity s
local instance instModelOpenProgressLayerEquiv : Model M := modelPRA parity s
local notation "D" => s.Definable ES HE

theorem layerTestsScope (i : Nat) (F : Formula) (h : F∈layerTests n d i) :
    ∀ j∈F.free,j=0 := by
  unfold layerTests at h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  intro j hj
  have he := relationCodeScope _ _ (fun X _ k hk=>?_ ) j hj
  · omega
  · split at hk
    · exact tableUnary n d i k hk
    · simpa [Formula.free,NTerm.free] using hk

/-- The row for a particular tagged root is exactly the corresponding
actual finite closed-opening test, universally interpreted in the
full source-definable unary domain. Both directions are checked by
the real Skolem forest model and its actual ordinary accessibility row. -/
theorem layerRootIff (i : Nat) (hi : i<m) (j : Fin (layerTests n d i).length) (z : M) :
    row n d m parity s i (at1 (Skolem.rootPR (1+j.val)) z) ↔
      ∀ (Y : M→Prop),D (fun xs : Fin 1→M=>Y (xs 0)) →
        s.evalWith ES HE i Y (layerTests n d i)[j] (Skolem.initialEnv parity s z) := by
  let A := (layerTests n d i)[j]
  have hscope : ∀ k∈A.free,k=0 :=
    layerTestsScope n d i A (List.getElem_mem _)
  have hnegscope : ∀ k∈A.neg.free,k=0 := by simpa only [Formula.free_neg] using hscope
  have hpScope : ∀ k∈(Prenex.convert A.neg).formula.free,k=0 := by
    rwa [Prenex.convertFree]
  constructor
  · intro hrow Y dY
    by_contra hn
    have hp := (s.evalWithPrenex ES HE i Y A.neg _).mp ((evalWithNeg parity s i Y A _).mpr hn)
    have hpp := Skolem.initialFormula parity s i (Prenex.convert A.neg) Y z hpScope hp
    exact Skolem.rootReject n d m parity s i hi j z Y dY hpp hrow
  · intro h
    by_contra hn
    have hroot : outside n d m parity s i (branchRoot n d m parity s j.val z) := hn
    let Y := branchOracle n d m parity s i hi j.val z hroot
    have hd := branchOracleDef n d m parity s i hi j.val z hroot
    have hbad := branchOriginalTruth n d m parity s i hi j z hroot
    have hgood := h Y hd
    have he := evalWithFreeAgree parity s i Y A.neg
      (decodedEnv parity s (Skolem.semInit parity s z).env) (Skolem.initialEnv parity s z) (fun k hk=>?_ )
    · exact ((evalWithNeg parity s i Y A _).mp (he.mp hbad)) hgood
    · rw [hnegscope k hk]
      exact slotZ z Z

#print axioms layerRootIff
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
