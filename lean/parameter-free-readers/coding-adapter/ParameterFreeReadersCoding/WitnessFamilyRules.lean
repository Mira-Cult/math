import ParameterFreeReadersCoding.WitnessFamilyCode
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
open PRSource (graphAtom graphRename graphBody graphSymbol)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp andIntro andLeft andRight existsIntro existsElim)
variable {B : Bank}

def familyMember (Q : Formula) (v z : NTerm) (ρ : Nat→NTerm) : Formula :=
  .ex (.conj (graphAtom pairIndexPR [v.rename Nat.succ,.var 0] (z.rename Nat.succ))
    (inst2 Q (.var 0) (v.rename Nat.succ) (shiftAssignment ρ)))

def familyIn (Q : Formula) (z : NTerm) (ρ : Nat→NTerm) : Formula :=
  .ex (familyMember Q (.var 0) (z.rename Nat.succ) (shiftAssignment ρ))

def sliceIn (Q : Formula) (v x : NTerm) (ρ : Nat→NTerm) : Formula :=
  .ex (.conj (graphAtom pairIndexPR [v.rename Nat.succ,x.rename Nat.succ] (.var 0))
    (familyIn Q (.var 0) (shiftAssignment ρ)))

theorem familyMemberSubst (Q : Formula) (v z : NTerm) (ρ σ : Nat→NTerm) :
    (familyMember Q v z ρ).subst σ=familyMember Q (v.subst σ) (z.subst σ) (fun i=>(ρ i).subst σ) := by
  simp only [familyMember,Formula.subst,graphAtom,List.map_cons,List.map_nil,inst2_subst,shiftAssignment,renameShiftSub]; rfl

theorem familyInSubst (Q : Formula) (z : NTerm) (ρ σ : Nat→NTerm) :
    (familyIn Q z ρ).subst σ=familyIn Q (z.subst σ) (fun i=>(ρ i).subst σ) := by
  simp only [familyIn,Formula.subst,familyMemberSubst,shiftAssignment,renameShiftSub]; rfl

theorem sliceInSubst (Q : Formula) (v x : NTerm) (ρ σ : Nat→NTerm) :
    (sliceIn Q v x ρ).subst σ=sliceIn Q (v.subst σ) (x.subst σ) (fun i=>(ρ i).subst σ) := by
  simp only [sliceIn,Formula.subst,graphAtom,List.map_cons,List.map_nil,familyInSubst,shiftAssignment,renameShiftSub]; rfl

theorem familyMemberRename (Q : Formula) (v z : NTerm) (ρ : Nat→NTerm) (r : Nat→Nat) :
    (familyMember Q v z ρ).rename r=familyMember Q (v.rename r) (z.rename r) (fun i=>(ρ i).rename r) := by
  rw [Formula.rename_as_subst,familyMemberSubst,NTerm.rename_as_subst,NTerm.rename_as_subst]; rfl

theorem familyInRename (Q : Formula) (z : NTerm) (ρ : Nat→NTerm) (r : Nat→Nat) :
    (familyIn Q z ρ).rename r=familyIn Q (z.rename r) (fun i=>(ρ i).rename r) := by
  rw [Formula.rename_as_subst,familyInSubst,NTerm.rename_as_subst]; rfl

theorem sliceInRename (Q : Formula) (v x : NTerm) (ρ : Nat→NTerm) (r : Nat→Nat) :
    (sliceIn Q v x ρ).rename r=sliceIn Q (v.rename r) (x.rename r) (fun i=>(ρ i).rename r) := by
  rw [Formula.rename_as_subst,sliceInSubst,NTerm.rename_as_subst,NTerm.rename_as_subst]; rfl

theorem memberBodyAt (Q : Formula) (v x z : NTerm) (ρ : Nat→NTerm) :
    (.conj (graphAtom pairIndexPR [v.rename Nat.succ,.var 0] (z.rename Nat.succ))
      (inst2 Q (.var 0) (v.rename Nat.succ) (shiftAssignment ρ)) : Formula).at x=
      .conj (graphAtom pairIndexPR [v,x] z) (inst2 Q x v ρ) := by
  simp only [Formula.at,Formula.subst,graphAtom,List.map_cons,List.map_nil,inst2_subst,shiftAssignment]
  have h : ∀ t : NTerm,(t.rename Nat.succ).subst (argSub x)=t := by intro t; rw [NTerm.rename_subst]; exact NTerm.subst_var t
  simp only [h]; rfl

theorem familyBodyAt (Q : Formula) (v z : NTerm) (ρ : Nat→NTerm) :
    (familyMember Q (.var 0) (z.rename Nat.succ) (shiftAssignment ρ)).at v=familyMember Q v z ρ := by
  simp only [Formula.at,familyMemberSubst,shiftAssignment]
  have h : ∀ t : NTerm,(t.rename Nat.succ).subst (argSub v)=t := by intro t; rw [NTerm.rename_subst]; exact NTerm.subst_var t
  simp only [h]; rfl

theorem sliceBodyAt (Q : Formula) (v x z : NTerm) (ρ : Nat→NTerm) :
    (.conj (graphAtom pairIndexPR [v.rename Nat.succ,x.rename Nat.succ] (.var 0))
      (familyIn Q (.var 0) (shiftAssignment ρ)) : Formula).at z=
      .conj (graphAtom pairIndexPR [v,x] z) (familyIn Q z ρ) := by
  simp only [Formula.at,Formula.subst,graphAtom,List.map_cons,List.map_nil,familyInSubst,shiftAssignment]
  have h : ∀ t : NTerm,(t.rename Nat.succ).subst (argSub z)=t := by intro t; rw [NTerm.rename_subst]; exact NTerm.subst_var t
  simp only [h]; rfl

/-- The parameterized family formula is literally the unary packed
family template instantiated in the given ambient environment. -/
theorem instFamily (Q : Formula) (z : NTerm) (ρ : Nat→NTerm) : inst (packFamily Q) z ρ=familyIn Q z ρ := by
  unfold packFamily familyIn familyMember inst
  simp only [Formula.subst,graphAtom,List.map_cons,List.map_nil,inst2_subst]
  congr 5 <;> try rfl
  funext j
  simp only [env,NTerm.subst]
  rw [show 3+j=j+1+1+1 by omega]
  rfl

theorem readSliceFamily (Q : Formula) (v x : NTerm) :
    read (slice (packFamily Q) v) x=sliceIn Q v x NTerm.var := by
  rw [readSlice,instFamily]
  have he : env 1=shiftAssignment NTerm.var := by funext i; simp [env,shiftAssignment,NTerm.rename,Nat.add_comm]
  rw [he]; rfl

/-- A witnessed pair and its family membership introduce the packed
family by two actual existential rules. -/
def familyIntro {history : PR 2} {p : PR 3} (Q : Formula) (v x z : NTerm) (ρ : Nat→NTerm) (Γ : Sequent)
    (g : Derives B (runtimeTruth history p) Γ (graphAtom pairIndexPR [v,x] z))
    (a : Derives B (runtimeTruth history p) Γ (inst2 Q x v ρ)) : Derives B (runtimeTruth history p) Γ (familyIn Q z ρ) := by
  apply existsIntro v
  rw [familyBodyAt]
  apply existsIntro x
  rw [memberBodyAt]
  exact andIntro g a

/-- The slice introduction is an actual finite source proof using the
literal total pairing graph, not a set comprehension axiom. -/
def sliceIntro (history : PR 2) (p : PR 3) (Q : Formula) (v x : NTerm) (ρ : Nat→NTerm) :
    Derives B (runtimeTruth history p) [inst2 Q x v ρ] (sliceIn Q v x ρ) := by
  apply withGraph (runtimeParity history p) pairIndexPR [v,x] rfl
  simp only [graphBody,List.map_cons,List.map_nil,inst2_rename,sliceInRename]
  let v' := v.rename Nat.succ
  let x' := x.rename Nat.succ
  let ρ' := shiftAssignment ρ
  let G := graphAtom pairIndexPR [v',x'] (.var 0)
  let Γ : Sequent := [G,inst2 Q x' v' ρ']
  change Derives B (runtimeTruth history p) Γ (sliceIn Q v' x' ρ')
  have g : Derives B (runtimeTruth history p) Γ G := hyp (by simp [Γ])
  have a : Derives B (runtimeTruth history p) Γ (inst2 Q x' v' ρ') := hyp (by simp [Γ])
  have d := familyIntro (history:=history) (p:=p) Q v' x' (.var 0) ρ' Γ g a
  apply existsIntro (.var 0)
  rw [sliceBodyAt]
  exact andIntro g d

#print axioms familyIntro
#print axioms sliceIntro
end ParameterFreeReaders.Buchholz.ID.Candidates
