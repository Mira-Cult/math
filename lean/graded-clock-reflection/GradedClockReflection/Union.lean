import GradedClockReflection.Threshold
import ArithmeticCalculus.Support

namespace GradedClockReflection.Union
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open Aperture.PRA Aperture.Graded Aperture.Graded.PrimitiveDescent.Encoded
open Z3Source Z3Source.Diagram
open GradedClockReflection.Matrix GradedClockReflection.StockUpper GradedClockReflection.Henkin
open StockProvability.Logic StockProvability.Checker

theorem matrixRestrict {M : Type} [Ops M] [Model M] (g : Nat) (b n : M)
    (h : at2 unionMatrix n b=O) : at2 (gradeMatrix g) n b=O := by
  by_cases hg : F (G b)=Aperture.PRA.lit g
  · have hz : at1 Wide.literalValid (at2 allGrades n b)=Z := by
      apply Classical.byContradiction
      intro hn
      unfold unionMatrix at h
      unfold at2 at h
      rw [eqIfDiff] at h
      · rw [Equations.zero] at h
        exact Equations.nz _ h.symm
      · simpa only [pra_eval,at2] using hn
    rw [allAt,hg,Specialize.sameValid] at hz
    apply matrixOne
    rw [addressAt,hz]
    exact fun eq => Equations.nz _ eq.symm
  · unfold gradeMatrix at2
    rw [eqIfDiff]
    · simp only [pra_eval]; rfl
    · simpa only [pra_eval] using hg

theorem restriction {k : Nat} (hk : 2≤k) (g : Nat) :
    Prov (⟨.imp (sentence unionMatrix) (sentence (gradeMatrix g)),by
      simp [Fm.wf,sentenceWf hk]⟩ : Sentence k) := by
  apply truthProv
  intro M
  have ready : (Fm.imp (sentence unionMatrix) (sentence (gradeMatrix g))).wf (Ctx.empty k)=true := by
    simp [Fm.wf,sentenceWf hk]
  apply (Says.arr (Says.same _) (Says.same _)
    ⟨Ctx.empty k,by simp [Ctx.empty],ready⟩).mpr
  intro h
  apply (sentenceSays M hk _).mpr
  intro b
  obtain ⟨n,hn⟩ := (sentenceSays M hk _).mp h b
  let B : Base := ⟨k,hk,M⟩
  exact ⟨n,(StockProvability.DiagonalSemantics.graphAccept2 B _ n b).mpr
    (matrixRestrict g (Numerics.lit B b) (Numerics.lit B n)
      ((StockProvability.DiagonalSemantics.graphAccept2 B _ n b).mp hn))⟩

theorem noFinite (consistent : ∀ g, ¬Prov (contradiction g)) (k : Nat) :
    ¬∃ f : Pf, infer (Ctx.empty k) f=some ⟨[],[sentence unionMatrix]⟩ := by
  intro h
  let g := k-2
  let k' := g+2
  have le : k≤k' := by dsimp [k',g]; omega
  obtain ⟨f,hf⟩ := h
  have h' : infer (Ctx.empty (g+2)) f=some ⟨[],[sentence unionMatrix]⟩ :=
    Support.liftCheck hf le
  let a : Sentence (g+2) := ⟨sentence unionMatrix,sentenceWf (by omega) _⟩
  let b : Sentence (g+2) := ⟨sentence (gradeMatrix g),sentenceWf (by omega) _⟩
  have e : Prov (implies a b) := restriction (by omega) g
  have p : Prov a := ⟨f,h'⟩
  exact GradedClockReflection.Threshold.notStock g (consistent g) (StockProvability.Logic.mp p e)

theorem noUnion (consistent : ∀ g, ¬Prov (contradiction g)) :
    ¬∃ f : Pf, Support.inferOmega f=some ⟨[],[sentence unionMatrix]⟩ := by
  rintro ⟨f,hf⟩
  obtain ⟨k,h⟩ := (Support.finiteSupport f _).mp hf
  exact noFinite consistent k ⟨f,h⟩

#print axioms matrixRestrict
#print axioms restriction
#print axioms noUnion
end GradedClockReflection.Union
