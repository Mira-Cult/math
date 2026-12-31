import ParameterFreeReadersCoding.OracleTagCases
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates (em useSequent)
open Candidates.ND (Derives hyp theoremIn andIntro andLeft andRight orLeft orRight orElim contradiction existsIntro existsElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

noncomputable def tagTotal (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (ps : List (Nat×Formula)) (t : NTerm)
    (total : ∀ n P, (n,P)∈ps→StandardProof B truth [.ex P]) :
    StandardProof B truth [tagTotalFormula eq ps t] := by
  induction ps with
  | nil=>
    change Derives B truth [] (tagTotalFormula eq [] t)
    unfold tagTotalFormula
    apply existsIntro (.num 0)
    rw [tagTotalAt]
    exact numEqProof _ hEq _ _
  | cons a ps ih=>
    rcases a with ⟨n,P⟩
    change Derives B truth [] (tagTotalFormula eq ((n,P)::ps) t)
    let E := Formula.arith eq [t,.num n] true
    apply orElim (em [] E)
    · apply existsElim (theoremIn (total n P List.mem_cons_self))
      change Derives B truth [P,E.rename Nat.succ] (.ex
        ((tagCases eq (tagRename ((n,P)::ps) Nat.succ) (t.rename Nat.succ) (.var 0)).rename (renLift Nat.succ)))
      apply existsIntro (.var 0)
      rw [Candidates.liftRenameAt]
      unfold tagRename tagCases
      simp only [List.map_cons]
      apply orLeft
      apply andIntro
      · exact hyp (List.mem_cons_of_mem _ List.mem_cons_self)
      · rw [Candidates.liftRenameAt]
        exact hyp List.mem_cons_self
    · let D:=tagCases eq (tagRename ps Nat.succ) (t.rename Nat.succ) (.var 0)
      apply existsElim (theoremIn (ih (fun n P h=>total n P (List.mem_cons_of_mem _ h))) :
        Derives B truth [E.neg] (.ex D))
      change Derives B truth [D,E.neg.rename Nat.succ] (.ex
        ((tagCases eq (tagRename ((n,P)::ps) Nat.succ) (t.rename Nat.succ) (.var 0)).rename (renLift Nat.succ)))
      apply existsIntro (.var 0)
      rw [Candidates.liftRenameAt]
      unfold tagRename tagCases
      simp only [List.map_cons]
      apply orRight
      apply andIntro
      · exact hyp (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact hyp List.mem_cons_self

#print axioms tagTotal
end ParameterFreeReaders.Buchholz.ID.ND
