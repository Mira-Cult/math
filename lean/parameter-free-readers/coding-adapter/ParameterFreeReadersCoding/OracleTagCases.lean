import ParameterFreeReadersCoding.OracleTaskTruth
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates (em useSequent)
open Candidates.ND (Derives hyp theoremIn andIntro andLeft andRight orLeft orRight orElim contradiction existsIntro existsElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- A finite tagged family of arbitrary unary entry specifications.
The unmatched tag gets the default value zero. -/
def tagCases (eq : Nat) (ps : List (Nat×Formula)) (t z : NTerm) : Formula :=
  match ps with
  | []=>.arith eq [z,.num 0] true
  | (n,P)::ps=>.disj
    (.conj (.arith eq [t,.num n] true) (P.at z))
    (.conj (.arith eq [t,.num n] false) (tagCases eq ps t z))

def tagRename (ps : List (Nat×Formula)) (r : Nat→Nat) :=
  ps.map (fun (n,P)=>(n,P.rename (renLift r)))

def tagTotalFormula (eq : Nat) (ps : List (Nat×Formula)) (t : NTerm) : Formula :=
  .ex (tagCases eq (tagRename ps Nat.succ) (t.rename Nat.succ) (.var 0))

theorem tagCasesSubst (eq : Nat) (ps : List (Nat×Formula)) (t z : NTerm) (σ : Nat→NTerm) :
    (tagCases eq ps t z).subst σ=tagCases eq
      (ps.map (fun (n,P)=>(n,P.subst (subLift σ)))) (t.subst σ) (z.subst σ) := by
  induction ps with
  | nil=>rfl
  | cons a ps ih=>
    rcases a with ⟨n,P⟩
    simp only [tagCases,List.map_cons,Formula.subst,Formula.at_subst,ih]
    rfl

theorem tagRenameCancel (ps : List (Nat×Formula)) (z : NTerm) :
    (tagRename ps Nat.succ).map (fun (n,P)=>(n,P.subst (subLift (argSub z))))=ps := by
  induction ps with
  | nil=>rfl
  | cons a ps ih=>
    rcases a with ⟨n,P⟩
    simp only [tagRename,List.map_cons,List.cons.injEq,Prod.mk.injEq,true_and]
    constructor
    · have h := Candidates.shiftPredAt P z
      rw [Candidates.shiftPredRename]
      exact h
    · exact ih

theorem tagTotalAt (eq : Nat) (ps : List (Nat×Formula)) (t z : NTerm) :
    (tagCases eq (tagRename ps Nat.succ) (t.rename Nat.succ) (.var 0)).at z=
      tagCases eq ps t z := by
  rw [Formula.at,tagCasesSubst,tagRenameCancel,shiftCancel]
  rfl

#print axioms tagTotalAt
end ParameterFreeReaders.Buchholz.ID.ND
