import GradedClockReflection.NativeLower
import GradedClockReflection.NextSort
import StockProvability.PRGraphProof
import StockProvability.Diagonal

/-! Exact controlled source-theory threshold. The only premise is
ordinary consistency of the specified source calculus. -/
namespace GradedClockReflection.Threshold
open Z3Source
open StockProvability.Logic StockProvability.Checker
open GradedClockReflection.StockUpper GradedClockReflection.Matrix
open StockProvability.DerivabilityD3

def controlled (g : Nat) : Sentence (g+2) :=
  ⟨sentence (gradeMatrix g),sentenceWf (by omega) _⟩

theorem notStock (g : Nat) (consistent : ¬Prov (contradiction g)) :
    ¬∃ f : Pf, infer (Ctx.empty (g+2)) f=some ⟨[],[sentence (gradeMatrix g)]⟩ := by
  intro h
  have hh : Prov (controlled g) := h
  have e : Prov (implies (controlled g) (con g)) := NativeLower.nativeImplicationStock (by omega) g
  exact StockProvability.ModelTransfer.second g (StockProvability.ModusPonens.mpLaw g)
    (positiveLaw g) (StockProvability.Diagonal.diagonalActual g) consistent (StockProvability.Logic.mp hh e)

theorem strictThreshold (g : Nat) (consistent : ¬Prov (contradiction g)) :
    (¬∃ f : Pf, infer (Ctx.empty (g+2)) f=some ⟨[],[sentence (gradeMatrix g)]⟩) ∧
    (∃ f : Pf, infer (Ctx.empty (g+3)) f=some ⟨[],[sentence (gradeMatrix g)]⟩) :=
  ⟨notStock g consistent,nextSort g⟩

#print axioms notStock
#print axioms strictThreshold
end GradedClockReflection.Threshold
