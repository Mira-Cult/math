import OrdinalAnalysisAdaptersSelectedArithmeticSource436.TowerOrder
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetCountOrder
import PRAL2Bridge.PRAProgramsModelTransfer
import PRALogic.ModelAutomation.PackedArithmetic

set_option autoImplicit false
namespace OrdinalAnalysisAdaptersSelectedArithmeticSource436
open Aperture.Bridge Aperture.Code
open OrdinalProperties.Goodstein.Coded
open OrdinalProperties.Goodstein.Model
attribute [local instance] Classical.propDecidable
open BeeperPA.Ordinal.Coding
open Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
open Aperture.PRA.Object
open L2Logic.ACA0.Context

def domA (j:Nat) : PR 2 := two domainCode (constant j) (.proj 0)
def domB (j:Nat) : PR 2 := two domainCode (constant j) (.proj 1)

theorem towerModelEval {M:Type}[Ops M][Model M](j:Nat)(xs:Fin 2→M) :
    eval (towerComparator j) xs =
      if eval (domA j) xs=O then
        if eval (domB j) xs=O then eval rawLess xs else Z
      else if eval (domB j) xs=O then O else eval ltProgram xs := by
  unfold towerComparator domA domB
  simp only [eqIfE',constE,Equations.zero]
  rfl

/-- Local actual object-PRA comparator laws, not standard-model facts. -/
theorem legalComparison (j:Nat) :
    Derives plain [] (.imp (predicateFormula (towerComparator j))
      (.imp (predicateFormula (domA j)) (.imp (predicateFormula (domB j)) (predicateFormula rawLess)))) := by
  apply complete
  intro M _ _ _ ν _
  simp only [Fm.holds,predicateFormula,programTm,Tm.val,Tm.valSucc,Tm.valZero]
  intro h ha hb
  change eval (towerComparator j) (fun i=>ν i.val)=O at h
  change eval (domA j) (fun i=>ν i.val)=O at ha
  change eval (domB j) (fun i=>ν i.val)=O at hb
  rw [towerModelEval,ite_eq_left ha,ite_eq_left hb] at h
  exact h

theorem invalidComparisonRetainsInvalid (j:Nat) :
    Derives plain [] (.imp (predicateFormula (towerComparator j))
      (.imp (.imp (predicateFormula (domB j)) .bot)
        (.imp (predicateFormula (domA j)) .bot))) := by
  apply complete
  intro M _ _ _ ν _
  simp only [Fm.holds,predicateFormula,programTm,Tm.val,Tm.valSucc,Tm.valZero]
  intro h hb ha
  change eval (towerComparator j) (fun i=>ν i.val)=O at h
  change eval (domA j) (fun i=>ν i.val)=O at ha
  change eval (domB j) (fun i=>ν i.val)≠O at hb
  rw [towerModelEval,ite_eq_left ha,ite_eq_right hb] at h
  exact Equations.nz _ h.symm

theorem invalidComparisonNatural (j:Nat) :
    Derives plain [] (.imp (predicateFormula (towerComparator j))
      (.imp (.imp (predicateFormula (domB j)) .bot) (predicateFormula ltProgram))) := by
  apply complete
  intro M _ _ _ ν _
  simp only [Fm.holds,predicateFormula,programTm,Tm.val,Tm.valSucc,Tm.valZero]
  intro h hb
  change eval (towerComparator j) (fun i=>ν i.val)=O at h
  change eval (domB j) (fun i=>ν i.val)≠O at hb
  have ha' : eval (domA j) (fun i=>ν i.val) ≠ O := by
    intro eq
    rw [towerModelEval,ite_eq_left eq,ite_eq_right hb] at h
    exact Equations.nz _ h.symm
  rw [towerModelEval,ite_eq_right ha',ite_eq_right hb] at h
  exact h

#print axioms legalComparison
#print axioms invalidComparisonRetainsInvalid
#print axioms invalidComparisonNatural
end OrdinalAnalysisAdaptersSelectedArithmeticSource436
