import SourceProofTransport.Sponsor.StockSponsorFolds

/-! The syntax encoding interface, independent of the numerical fold. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static
open Z3Source (NumTm Tm Fm Pf Seq PAAxiom)
open StockIndexedUnifiedPRScaffold (nodeCode)
open StockIndexedSourcePRScope (packVec)
open Aperture.Tier.RigidLazyCompiler
open Aperture.Tier.RigidLazyCompiler.SourceCodes (ax)

instance : Pack NumTm := ⟨SourceCodes.number⟩
instance : Pack Tm := ⟨SourceCodes.term⟩
instance : Pack Fm := ⟨SourceCodes.form⟩
instance : Pack Seq := ⟨SourceCodes.seq⟩
instance : Pack Pf := ⟨SourceCodes.proof⟩
instance : Pack PAAxiom := ⟨ax⟩

theorem source_node (tag : Nat) (args : List Nat) :
    SourceCodes.node tag args = nodeCode tag args := by
  rw [SourceCodes.node,packVec]; rfl

end StockSponsor.Static
