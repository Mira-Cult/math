import OrdinalAnalysisAdaptersBuchholzPRA436.ComparatorOrder
import OrdinalAnalysisAdaptersBuchholzPRA436.BuchholzTagPRA

/-! Literal object-PRA order laws for conventional Buchholz codes. -/
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.PRAModel
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Object
def compareFm (a b : Tm) : Fm := .eq (.two comparePR a b) (.succ .zero)

theorem compareTransDerives (a b c : Tm) :
    Aperture.PRA.Object.Derives plain [] (.imp (compareFm a b) (.imp (compareFm b c) (compareFm a c))) := by
  apply complete
  intro M o m _ ν _
  simp only [Fm.holds,compareFm,Tm.valTwo,Tm.valSucc,Tm.valZero]
  exact cmpTransitive _ _ _

theorem compareIrreflDerives (a : Tm) :
    Aperture.PRA.Object.Derives plain [] (compareFm a a).neg := by
  apply complete
  intro M o m _ ν _
  simp only [Fm.holds,Fm.neg,compareFm,Tm.valTwo,Tm.valSucc,Tm.valZero,cmpIrrefl]
  intro h
  exact Equations.nz _ h.symm

variable {M : Type} [Ops M] [Model M]
omit [Ops M] [Model M] in
private theorem push0 {n : Nat} (x : M) (v : Fin n→M) : push x v 0=x := rfl
omit [Ops M] [Model M] in
private theorem push1 {n : Nat} (x y : M) (v : Fin n→M) : push x (push y v) 1=y := rfl

theorem principalSameOrder (i a b : M)
    (h : at2 principalComparePR (pairN i a) (pairN i b)=Aperture.PRA.O) :
    at2 comparePR a b=Aperture.PRA.O := by
  unfold at2 principalComparePR at h
  simp only [twoE,oneE,Equations.proj,push0,push1,singletonM] at h
  change at2 comparePR (node i a Z) (node i b Z)=Aperture.PRA.O at h
  by_cases e : a=b
  · subst b
    rw [cmpIrrefl] at h
    exact False.elim (Equations.nz _ h.symm)
  · rw [cmpSameArg _ _ _ _ _ e] at h
    exact h

#print axioms compareTransDerives
#print axioms compareIrreflDerives
#print axioms principalSameOrder
end ParameterFreeReaders.Buchholz.PRAModel

namespace ParameterFreeReaders.ObjectID.PRAModel
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.PRA.Object
open Buchholz.PRAModel (compareFm principalSameOrder)

def pairSameMatrix (i : Nat) : Fm :=
  .imp (tagFm 12 [litTm i,.var 0,.var 2])
    (.imp (tagFm 12 [litTm i,.var 1,.var 3])
      (.imp (tagFm 2 [.var 3,.var 2]) (compareFm (.var 1) (.var 0))))

theorem pairSameDerives (i : Nat) :
    Aperture.PRA.Object.Derives plain [] (pairSameMatrix i) := by
  apply complete
  intro M o m _ ν _
  simp only [pairSameMatrix,tagFm,Fm.holds,tagTmVal,packTmCons,packTmNil,
    litTmVal,Tm.valSucc,Tm.valZero,varTmVal,compareFm,Tm.valTwo]
  intro hp hq hlt
  have ep := (pairTagModel (lit i) (ν 0) (ν 2)).mp hp
  have eq := (pairTagModel (lit i) (ν 1) (ν 3)).mp hq
  have hl := (principalLTTagModel (ν 3) (ν 2)).mp hlt
  rw [← ep,← eq] at hl
  exact principalSameOrder _ _ _ hl

#print axioms pairSameDerives
end ParameterFreeReaders.ObjectID.PRAModel
