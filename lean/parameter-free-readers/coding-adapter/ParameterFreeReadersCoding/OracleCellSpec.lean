import ParameterFreeReadersCoding.OracleEntryCorrectRead
import ParameterFreeReadersCoding.AnalyticEntryRead
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (GraphParity)
open Candidates (useSequent)
open Candidates.ND (Derives theoremIn)
variable {B : Bank} {truth : Nat→List Nat→Bool} {Γ : Sequent}

def useTwo {A C D : Formula} (d : Derives B truth [A,C] D)
    (ha : Derives B truth Γ A) (hc : Derives B truth Γ C) : Derives B truth Γ D :=
  useSequent [A,C] d (fun q h=>by
    by_cases he:q=A
    · subst q; exact ha
    · have he':q=C := by simpa [he] using h
      subst q; exact hc)

noncomputable def taskCellSpec (parity : GraphParity truth) (lt eq oracle : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (W F C : Formula) (root k z e : NTerm) (tag : Nat) (ρ : Nat→NTerm)
    (h : (tag,C)∈oracleTasks 1 F)
    (hC : Derives B truth Γ (entryCorrect lt eq (analyticEntryTemplate eq oracle W F) root k z ρ))
    (hG : Derives B truth Γ (keyGraph tag e k)) :
    Derives B truth Γ (taskSpec eq oracle (W.subst (subLift ρ)) C e z) := by
  let V:=W.subst (subLift ρ)
  have hd:=useTwo (entryPositiveRead parity lt eq oracle hLt hEq W F root k z e tag ρ) hC hG
  have hr:=useTwo (analyticEntryRead parity eq oracle hEq V F k z (.num tag) e) hd hG
  exact useTwo (taggedTaskRead eq oracle hEq V F C e (.num tag) z tag h) hr (numEqProof _ hEq _ _)

noncomputable def bitCellSpec (parity : GraphParity truth) (lt eq oracle : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (W F : Formula) (root k z e : NTerm) (ρ : Nat→NTerm)
    (hC : Derives B truth Γ (entryCorrect lt eq (analyticEntryTemplate eq oracle W F) root k z ρ))
    (hG : Derives B truth Γ (keyGraph 0 e k)) :
    Derives B truth Γ (bitSpec eq (W.subst (subLift ρ)) e z) := by
  let V:=W.subst (subLift ρ)
  have hd:=useTwo (entryPositiveRead parity lt eq oracle hLt hEq W F root k z e 0 ρ) hC hG
  have hr:=useTwo (analyticEntryRead parity eq oracle hEq V F k z (.num 0) e) hd hG
  exact useTwo (taggedBitRead eq oracle hEq V F e (.num 0) z) hr (numEqProof _ hEq _ _)

#print axioms taskCellSpec
#print axioms bitCellSpec
end ParameterFreeReaders.Buchholz.ID.ND
