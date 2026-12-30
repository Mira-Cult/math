import OriginalSeedRecoder.Transport.PrinterFormula

/-! Diagram machines implement uniform labelled folds with changing
    inherited parameters, including at nonstandard coded formulas. -/
namespace Aperture.PRA.Finite.Printer
open Bridge Code
open Graded.PrimitiveDescent
open Graded.PrimitiveDescent.Walk
variable {M : Type} [Ops M] [Model M]

open Exec (eqv eqvE eqvHit eqvMiss less lessE small large ltLit leOrLt litInjective)


def dia (D : Diagram) : Schema := ⟨D.walk,left arg,fmProfile⟩
def frameD (t d : M) := pairN Z (pairN t d)
def closeD (D : Diagram) (t x y : M) := at1 D.close (pairN t (pairN x y))
def shiftD (D : Diagram) (s a : M) := at1 D.shift (pairN s a)
variable (D : Diagram)

theorem syntaxD (i : M) : (dia D).syntaxN i = F i := by
  simp only [Schema.syntaxN,dia,at1,pra_eval]

theorem startD (i : M) :
    let f := F i
    let t := F f
    let d := G f
    let a := G i
    at1 (dia D).w.enter i =
      less t (lit 3) (ret (at1 D.atom i))
        (eqv t (lit 3) (req (pairN d a) (frameD t Z))
          (less t (lit 7)
            (req (pairN (F d) a) (pairN O (pairN t (pairN (G d) a))))
            (req (pairN (G d) (shiftD D (F d) a)) (frameD t (F d))))) := by
  simp only [dia,Diagram.walk,at1,lessE,eqvE,frameD,shiftD,pra_eval];rfl

theorem stopD (t x y : M) :
    at1 (dia D).w.back (pairN (frameD t x) y) = ret (closeD D t x y) := by
  simp only [dia,Diagram.walk,at1,frameD,closeD,pra_eval]

theorem nextD (t x y : M) :
    at1 (dia D).w.back (pairN (pairN O (pairN t x)) y) = req x (frameD t y) := by
  simp only [dia,Diagram.walk,at1,frameD,pra_eval,O];rfl

theorem validD : (dia D).Valid M := by
  refine ⟨fmSafe,?_⟩
  intro i
  simp only [Schema.Local,syntaxD,show (dia D).geometry = fmProfile from rfl,
    fmArity,fmLeft,fmRight,startD]
  rcases fmCases (F (F i)) with a|a|⟨a,b⟩|⟨a,b⟩
  · rw [small a,small a]
    exact .inl ⟨rfl,_,rfl⟩
  · rw [large (show lit 3 ≤ₚ F (F i) by rw [a];exact leR _),eqvHit _ _ a,
      large (show lit 3 ≤ₚ F (F i) by rw [a];exact leR _),eqvHit _ _ a,
      eqvHit _ _ a]
    exact .inr ⟨Equations.nz _,_,_,rfl,fstPair ..,.inl ⟨by first | rfl | exact True.intro,fun v => ⟨_,stopD ..⟩⟩⟩
  · have e := leTrans (leStep _) a
    have n := (ltNe a).symm
    simp only [large e,eqvMiss _ _ n,small b]
    exact .inr ⟨twoPositive,_,_,rfl,fstPair ..,.inr ⟨twoNotOne,fun v =>
      ⟨_,_,nextD ..,fstPair ..,fun u => ⟨_,stopD ..⟩⟩⟩⟩
  · have e := leTrans (leStep _) a
    have n := (ltNe a).symm
    simp only [large e,eqvMiss _ _ n,large b]
    exact .inr ⟨Equations.nz _,_,_,rfl,fstPair ..,.inl ⟨by first | rfl | exact True.intro,fun v => ⟨_,stopD ..⟩⟩⟩

#print axioms validD
end Aperture.PRA.Finite.Printer