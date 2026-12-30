import StockSponsorTheoryLeafPR

/-! Lift any verified source-address route to the actual retained
theory reader. The operation is numerical, even though the soundness
premise names the original typed Handle that authorized its aperture. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsorProviderFromAddress
open Z3Source
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)
open StockIndexedCutTree (Frame)
open StockSponsor.Static
open StockSponsor.Static.Provider (leafPR leaf_exact)
open Aperture.Bridge (PR test)
open Aperture.Code
open Aperture.Tier.RigidLazyCompiler.SourceCodes (root)
open StockIndexedUnifiedPRScaffold (vec)

def compose (lookup : PR 2) : PR 2 :=
  let address := two lookup (.proj 0) (.proj 1)
  chooseZero address .zero (inc (one leafPR (one pred address)))

theorem run (lookup : PR 2) (r p : Nat) :
    test (compose lookup) r p =
      if test lookup r p = 0 then 0 else
        unary leafPR (test lookup r p-1)+1 := by
  unfold test compose
  simp only [runChoose,runOne,runTwo,runInc,runPred,PR.eval]
  rfl

theorem actual (lookup : PR 2) {R : Root} {k : Nat} {F : Frame}
    (hk : 1 < k) (h : Handle R k F)
    (kind : (StockTheoryLeafEnvelope.asRule h.source.cursor.proof).isSome = true)
    (found : test lookup (root R) (vec h.source.path) =
      code (Occurrence.address (Occurrence.locate hk h))+1) :
    test (compose lookup) (root R) (vec h.source.path) =
      Occurrence.written (Occurrence.locate hk h)+1 := by
  rw [run,found,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]
  exact congrArg (fun z => z+1) (leaf_exact (Occurrence.locate hk h) kind)

#print axioms actual
end StockSponsorProviderFromAddress
