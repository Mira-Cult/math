
import SourceProofTransport.Lazy.StockLazyUnifiedRigidTotal
import StockLazyUnifiedRigidQuiet

set_option warningAsError true

namespace Aperture.Tier.RigidLazyCompiler
open Z3Source
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (canonicalRoot rootHandle)

theorem inferredRigidRoot (R : Root) (q : Seq)
    (accepted : infer R.context R.original = some q)
    (hk : 1 < R.context.length) (rigid : IsRigid R.original) :
    let root := rootHandle R q accepted hk
    ∃ b : Body (canonicalRoot R q), ∃ owned : Emits hk (.authored root) b,
      compile? hk (4*nodes R.original) (.authored root) = some ⟨b,owned⟩ ∧
      QuietCode b.1 ∧
      Nonempty (Source.Tame.Check 0 (layout (canonicalRoot R q)) b.1 .ground) := by
  dsimp only
  let u := rootHandle R q accepted hk
  have authored : u.source.cursor.proof = R.original := rfl
  obtain ⟨b,own,actual⟩ := actualRigidCompilation hk u (authored.symm ▸ rigid)
  exact ⟨b,own,actual,quietEmission own,⟨checked b⟩⟩

#print axioms inferredRigidRoot
end Aperture.Tier.RigidLazyCompiler
