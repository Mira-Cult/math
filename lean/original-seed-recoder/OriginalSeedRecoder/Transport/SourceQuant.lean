import OriginalSeedRecoder.Transport.SourceQuantWitness
import OriginalSeedRecoder.Transport.SourceQuantEigen
import OriginalSeedRecoder.Transport.OmegaSetSeal
namespace Aperture.PRA.Finite.Expr.Plain

theorem binderSeal (M : Type) [Ops M] [Model M] : Quantifier.Seals M := by
  intro s v c a e j d k wf n
  exact View.sealSub k wf n

theorem step20 (M : Type) [Ops M] [Model M] : Step M 20 part20 := step20via M (binderSeal M)
theorem step22 (M : Type) [Ops M] [Model M] : Step M 22 part22 := step22via M (binderSeal M)

#print axioms step20
#print axioms step21
#print axioms step22
#print axioms step23
end Aperture.PRA.Finite.Expr.Plain
