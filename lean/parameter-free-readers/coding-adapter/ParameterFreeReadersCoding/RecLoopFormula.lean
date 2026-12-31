import ParameterFreeReadersCoding.RecSourceTransitions
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives imp hyp weaken theoremIn impIntro impElim allIntro allElim)
open Aperture.Bridge Aperture.KB
open PRSource
variable {B : Bank} {truth : Nat→List Nat→Bool}

def recNumeralPred (s : RuntimeSymbols) : Formula := .arith s.numeral [.var 0] true

def stepCandidate (s : RuntimeSymbols) (A : Formula) : Formula := arrow s (recNumeralPred s) (arrow s A A)

def loopReq (i : Nat) (A : Formula) (j n z f k : NTerm) (ρ : Nat→NTerm) : Formula :=
  let s := codedRuntimeSymbols i
  imp (inst A z ρ) (imp (inst (stepCandidate s A) f ρ) (imp (inst (good s A) k ρ) (loopOK i j n z f k)))

def loopK (i : Nat) (A : Formula) (j n z f : NTerm) (ρ : Nat→NTerm) : Formula :=
  .all (loopReq i A (j.rename Nat.succ) (n.rename Nat.succ) (z.rename Nat.succ) (f.rename Nat.succ) (.var 0) (shiftAssignment ρ))

def loopF (i : Nat) (A : Formula) (j n z : NTerm) (ρ : Nat→NTerm) : Formula :=
  .all (loopK i A (j.rename Nat.succ) (n.rename Nat.succ) (z.rename Nat.succ) (.var 0) (shiftAssignment ρ))

def loopZ (i : Nat) (A : Formula) (j n : NTerm) (ρ : Nat→NTerm) : Formula :=
  .all (loopF i A (j.rename Nat.succ) (n.rename Nat.succ) (.var 0) (shiftAssignment ρ))

def loopAll (i : Nat) (A : Formula) (n : NTerm) (ρ : Nat→NTerm) : Formula :=
  .all (loopZ i A (.var 0) (n.rename Nat.succ) (shiftAssignment ρ))

theorem loopOKSubst (i : Nat) (j n z f k : NTerm) (σ : Nat→NTerm) :
    (loopOK i j n z f k).subst σ=loopOK i (j.subst σ) (n.subst σ) (z.subst σ) (f.subst σ) (k.subst σ) := by
  simp only [loopOK,graphOK,Formula.subst,List.map_append,List.map_cons,List.map_nil,renameShiftSub]
  rfl

theorem loopReqSubst (i : Nat) (A : Formula) (j n z f k : NTerm) (ρ σ : Nat→NTerm) :
    (loopReq i A j n z f k ρ).subst σ=loopReq i A (j.subst σ) (n.subst σ) (z.subst σ)
      (f.subst σ) (k.subst σ) (fun q=>(ρ q).subst σ) := by
  simp only [loopReq,imp,Formula.subst,Formula.neg_subst,inst_subst,loopOKSubst]

theorem loopKSubst (i : Nat) (A : Formula) (j n z f : NTerm) (ρ σ : Nat→NTerm) :
    (loopK i A j n z f ρ).subst σ=loopK i A (j.subst σ) (n.subst σ) (z.subst σ)
      (f.subst σ) (fun q=>(ρ q).subst σ) := by
  simp only [loopK,Formula.subst,loopReqSubst,shiftAssignment,renameShiftSub]
  rfl

theorem loopFSubst (i : Nat) (A : Formula) (j n z : NTerm) (ρ σ : Nat→NTerm) :
    (loopF i A j n z ρ).subst σ=loopF i A (j.subst σ) (n.subst σ) (z.subst σ)
      (fun q=>(ρ q).subst σ) := by
  simp only [loopF,Formula.subst,loopKSubst,shiftAssignment,renameShiftSub]
  rfl

theorem loopZSubst (i : Nat) (A : Formula) (j n : NTerm) (ρ σ : Nat→NTerm) :
    (loopZ i A j n ρ).subst σ=loopZ i A (j.subst σ) (n.subst σ) (fun q=>(ρ q).subst σ) := by
  simp only [loopZ,Formula.subst,loopFSubst,shiftAssignment,renameShiftSub]
  rfl

theorem loopAllSubst (i : Nat) (A : Formula) (n : NTerm) (ρ σ : Nat→NTerm) :
    (loopAll i A n ρ).subst σ=loopAll i A (n.subst σ) (fun q=>(ρ q).subst σ) := by
  simp only [loopAll,Formula.subst,loopZSubst,shiftAssignment,renameShiftSub]
  rfl

theorem loopAllRename (i : Nat) (A : Formula) (n : NTerm) (ρ : Nat→NTerm) (r : Nat→Nat) :
    (loopAll i A n ρ).rename r=loopAll i A (n.rename r) (fun q=>(ρ q).rename r) := by
  rw [Formula.rename_as_subst,loopAllSubst,NTerm.rename_as_subst]
  rfl

theorem loopBodyJ (i : Nat) (A : Formula) (j n : NTerm) (ρ : Nat→NTerm) :
    (loopZ i A (.var 0) (n.rename Nat.succ) (shiftAssignment ρ)).at j=loopZ i A j n ρ := by
  simp only [Formula.at,loopZSubst,shiftAssignment,NTerm.shiftAt]
  rfl

theorem loopBodyZ (i : Nat) (A : Formula) (j n z : NTerm) (ρ : Nat→NTerm) :
    (loopF i A (j.rename Nat.succ) (n.rename Nat.succ) (.var 0) (shiftAssignment ρ)).at z=
      loopF i A j n z ρ := by
  simp only [Formula.at,loopFSubst,shiftAssignment,NTerm.shiftAt]
  rfl

theorem loopBodyF (i : Nat) (A : Formula) (j n z f : NTerm) (ρ : Nat→NTerm) :
    (loopK i A (j.rename Nat.succ) (n.rename Nat.succ) (z.rename Nat.succ) (.var 0) (shiftAssignment ρ)).at f=
      loopK i A j n z f ρ := by
  simp only [Formula.at,loopKSubst,shiftAssignment,NTerm.shiftAt]
  rfl

theorem loopBodyK (i : Nat) (A : Formula) (j n z f k : NTerm) (ρ : Nat→NTerm) :
    (loopReq i A (j.rename Nat.succ) (n.rename Nat.succ) (z.rename Nat.succ) (f.rename Nat.succ) (.var 0) (shiftAssignment ρ)).at k=
      loopReq i A j n z f k ρ := by
  simp only [Formula.at,loopReqSubst,shiftAssignment,NTerm.shiftAt]
  rfl

def loopElim (i : Nat) (A : Formula) (j n z f k : NTerm) (ρ : Nat→NTerm) (Γ : Sequent)
    (d : Derives B truth Γ (loopAll i A n ρ))
    (hz : Derives B truth Γ (inst A z ρ))
    (hf : Derives B truth Γ (inst (stepCandidate (codedRuntimeSymbols i) A) f ρ))
    (hk : Derives B truth Γ (inst (good (codedRuntimeSymbols i) A) k ρ)) :
    Derives B truth Γ (loopOK i j n z f k) := by
  unfold loopAll at d
  have d₁ := allElim j d
  rw [loopBodyJ] at d₁
  unfold loopZ at d₁
  have d₂ := allElim z d₁
  rw [loopBodyZ] at d₂
  unfold loopF at d₂
  have d₃ := allElim f d₂
  rw [loopBodyF] at d₃
  unfold loopK at d₃
  have d₄ := allElim k d₃
  rw [loopBodyK] at d₄
  unfold loopReq at d₄
  exact impElim (impElim (impElim d₄ hz) hf) hk

/-- Supply the local loop point proof under exactly four new
eigenvariables (counter, accumulator, function, continuation), then
discharge the three candidate assumptions. -/
def loopIntro (i : Nat) (A : Formula) (n : NTerm) (ρ : Nat→NTerm) (Γ : Sequent)
    (d : Derives B truth
      (inst (good (codedRuntimeSymbols i) A) (.var 0)
        (shiftAssignment (shiftAssignment (shiftAssignment (shiftAssignment ρ))))::
       inst (stepCandidate (codedRuntimeSymbols i) A) (.var 1)
        (shiftAssignment (shiftAssignment (shiftAssignment (shiftAssignment ρ))))::
       inst A (.var 2) (shiftAssignment (shiftAssignment (shiftAssignment (shiftAssignment ρ))))::
       (((Γ.map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ))
      (loopOK i (.var 3) ((((n.rename Nat.succ).rename Nat.succ).rename Nat.succ).rename Nat.succ)
        (.var 2) (.var 1) (.var 0))) : Derives B truth Γ (loopAll i A n ρ) := by
  unfold loopAll loopZ loopF loopK loopReq
  apply allIntro
  apply allIntro
  apply allIntro
  apply allIntro
  apply impIntro
  apply impIntro
  apply impIntro
  exact d

#print axioms loopElim
#print axioms loopIntro
end ParameterFreeReaders.Buchholz.ID.Candidates
