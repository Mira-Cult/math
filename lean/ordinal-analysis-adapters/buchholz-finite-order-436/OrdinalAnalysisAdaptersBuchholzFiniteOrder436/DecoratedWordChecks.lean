import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.DecoratedWordFold
import FiniteOrderAnalysis.HenkinWordOrder
set_option autoImplicit false
namespace ClassicalBuchholz.DecoratedWordNumeric
open Aperture.Bridge Aperture.Code
open ParameterFreeReaders.Buchholz (three four)

def yes {n : Nat} : PR n := inc .zero
def memStep : PR 4 := eqIf (.proj 0) (.proj 1) yes (.proj 3)
def memberPR : PR 2 := foldPR .zero memStep
def supportPR : PR 2 := foldPR .zero
  (eqIf (two memberPR (.proj 0) (.proj 1)) yes yes (.proj 3))
def digitPR : PR 2 := foldPR .zero (inc (pair (one FiniteOrderAnalysis.HenkinWordOrder.lengthCode (.proj 1)) (.proj 3)))
def increasingPR (r : PR 3) : PR 2 := foldPR yes
  (chooseZero (.proj 2) yes
    (eqIf (three r (.proj 0) (.proj 1) (hd (.proj 2))) yes (.proj 3) .zero))
def allIncreasingPR (r : PR 3) : PR 2 := foldPR yes
  (eqIf (two (increasingPR r) (.proj 0) (.proj 1)) yes (.proj 3) .zero)

namespace ModelSyntax
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open ClassicalBuchholz.FullNumeric.ModelSyntax
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def member (a w : M) := at2 memberPR a w
def support (a w : M) := at2 supportPR a w
def digit (w : M) := at2 digitPR Z w
def increasing (r : PR 3) (p w : M) := at2 (increasingPR r) p w
def allIncreasing (r : PR 3) (p w : M) := at2 (allIncreasingPR r) p w

theorem memberZero (a : M) : member a Z=Z := by
  unfold member memberPR
  exact (foldZero .zero memStep a).trans (Equations.zero _)
set_option linter.unusedSimpArgs false in
theorem memberCons (a h t : M) :
    member a (consN h t)=if a=h then O else member a t := by
  unfold member memberPR
  change fold _ _ a (consN h t)=_
  rw [foldCons]
  unfold at4 memStep yes
  rw [eqIfE']
  simp only [Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,show (1:Fin 4)=Fin.succ 0 by rfl,
    show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) by rfl,incE,Equations.zero,O]
  rfl

theorem supportZero (a : M) : support a Z=Z := by
  unfold support supportPR
  rw [show at2 (foldPR .zero _) a Z=at1 (.zero : PR 1) a from foldZero _ _ _]
  exact Equations.zero _
set_option linter.unusedSimpArgs false in
theorem supportCons (a h t : M) :
    support a (consN h t)=if member a h=O then O else support a t := by
  unfold support supportPR
  change fold _ _ a (consN h t)=_
  rw [foldCons]
  unfold at4 yes
  simp only [eqIfE',twoE,Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 4)=Fin.succ 0 by rfl,show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) by rfl,
    incE,Equations.zero,O]
  rfl

theorem digitZero : digit (Z:M)=Z := by
  unfold digit digitPR
  rw [show at2 (foldPR .zero _) Z Z=at1 (.zero : PR 1) (Z:M) from foldZero _ _ _]
  exact Equations.zero _
set_option linter.unusedSimpArgs false in
theorem digitCons (h t : M) :
    digit (consN h t)=consN (at1 FiniteOrderAnalysis.HenkinWordOrder.lengthCode h) (digit t) := by
  unfold digit digitPR
  change fold _ _ Z (consN h t)=_
  rw [foldCons]
  unfold at4 consN
  simp only [incE,pairE,oneE,Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 4)=Fin.succ 0 by rfl,show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) by rfl]
  rfl

theorem increasingZero (r : PR 3) (p : M) : increasing r p Z=O := by
  unfold increasing increasingPR
  rw [show at2 (foldPR yes _) p Z=at1 (yes : PR 1) p from foldZero _ _ _]
  unfold at1 yes O
  rw [incE,Equations.zero]
set_option linter.unusedSimpArgs false in
theorem increasingCons (r : PR 3) (p h t : M) :
    increasing r p (consN h t)=if t=Z then O else
      if at3 r p h (head t)=O then increasing r p t else Z := by
  unfold increasing increasingPR
  change fold _ _ p (consN h t)=_
  rw [foldCons]
  unfold at4 yes
  simp only [chooseE,Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (2:Fin 4)=Fin.succ (Fin.succ 0) by rfl]
  by_cases e:t=Z
  · rw [e,condZ,ite_eq_left rfl,incE,Equations.zero];rfl
  · rw [condNZ e,ite_eq_right e,eqIfE',threeE]
    simp only [headE,Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
      show (1:Fin 4)=Fin.succ 0 by rfl,show (2:Fin 4)=Fin.succ (Fin.succ 0) by rfl,
      show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) by rfl,
      incE,Equations.zero,O]
    rfl

theorem allIncreasingZero (r : PR 3) (p : M) : allIncreasing r p Z=O := by
  unfold allIncreasing allIncreasingPR
  rw [show at2 (foldPR yes _) p Z=at1 (yes : PR 1) p from foldZero _ _ _]
  unfold at1 yes O
  rw [incE,Equations.zero]
set_option linter.unusedSimpArgs false in
theorem allIncreasingCons (r : PR 3) (p h t : M) :
    allIncreasing r p (consN h t)=if increasing r p h=O then allIncreasing r p t else Z := by
  unfold allIncreasing allIncreasingPR
  change fold _ _ p (consN h t)=_
  rw [foldCons]
  unfold at4 yes
  simp only [eqIfE',twoE,Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 4)=Fin.succ 0 by rfl,show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) by rfl,
    incE,Equations.zero,O]
  rfl
#print axioms memberCons
#print axioms supportCons
#print axioms digitCons
#print axioms increasingCons
#print axioms allIncreasingCons
end ModelSyntax
end ClassicalBuchholz.DecoratedWordNumeric
