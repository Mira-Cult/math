import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSharpTableDomain
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressBranchScope
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressNativeDomain
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressNativeAtoms
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 200000
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open Aperture.Bridge Aperture.PRA UniformHenkin PRSource
open L2Logic.ACA0.DefinableSets
open Aperture.Graded Aperture.Graded.Port Aperture.Graded.Port.Numerical
open Aperture.Batch Aperture.KB Aperture.Tree
open Ordinal ParameterFreeReaders.Buchholz
open scoped Ordinal
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool}
variable (n d : Nat) (parity : GraphParity base)
variable (s : Seed (nativeBank n d n) (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressSharpLayerDomain : Ops M := modelOps parity s
local instance instModelOpenProgressSharpLayerDomain : Model M := modelPRA parity s

theorem nativeLayerDomain (atoms : AtomDictionary parity s) : LayerDomain n d parity s where
  tableDef i hi := actualTableDef n d parity s atoms i hi
  branchDef i hi j z hroot :=
    sourceDefinableDSet parity s atoms
      (branchOracleDef n d n parity s i hi j z hroot) (by
        rw [nativeBankLength]
        exact branchOracleDefLower n d n parity s i hi j z hroot)

#print axioms nativeLayerDomain
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
