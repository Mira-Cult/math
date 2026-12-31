import ParameterFreeReadersCoding.EnvEvalOracleEquivalence
set_option autoImplicit false
set_option maxRecDepth 1024
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom graphBody graphAt graphRename graphFunctional)
open Candidates (envConsPR useSequent)
open Candidates.ND (Derives hyp weaken theoremIn andIntro andLeft andRight orLeft orRight orElim
  allIntro allElim existsIntro existsElim impIntro impElim imp contradiction negIntro)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- The exact body of a quantified environment read, first after
instantiating the numerical argument, then the extended environment. -/
def oracleAllValue (C W : Formula) (j : Nat) (e a : NTerm) : Formula :=
  .disj (graphBody envConsPR [a,e]).neg (envEvalOracle C j W.shiftParams (.var 0))

theorem oracleAllValueAt (C W : Formula) (j : Nat) (e a y : NTerm) :
    (oracleAllValue C W j e a).at y =
      imp (graphAtom envConsPR [a,e] y) (envEvalOracle C j W y) := by
  unfold oracleAllValue imp
  simp only [Formula.at,Formula.subst,Formula.neg_subst,envEvalOracleSubst]
  rw [show (graphBody envConsPR [a,e]).subst (argSub y)=graphAtom envConsPR [a,e] y from graphAt _ _ _]
  rw [show W.shiftParams.subst (subLift (argSub y))=W from by
    exact shiftedAt _ _]
  rfl

theorem oracleAllOuter (C W : Formula) (j : Nat) (e : NTerm) :
    envEvalOracle (.all C) j W e=.all (.all (oracleAllValue C W.shiftParams j (e.rename Nat.succ) (.var 0))) := rfl

theorem oracleAllOuterAt (C W : Formula) (j : Nat) (e a : NTerm) :
    (Formula.all (oracleAllValue C W.shiftParams j (e.rename Nat.succ) (.var 0))).at a=
      .all (oracleAllValue C W j e a) := by
  simp only [Formula.at,Formula.subst,oracleAllValue,Formula.neg_subst,envEvalOracleSubst]
  have hW : W.shiftParams.shiftParams.subst (subLift (subLift (argSub a)))=W.shiftParams := by
    rw [Formula.shiftParamsSubst,shiftedAt]
  rw [hW]
  simp only [graphBody,graphAtomSubstEnv,List.map_cons,List.map_nil,renameShiftSub,shiftCancel]
  rfl

def oracleAllRead (C W : Formula) (j : Nat) (e a y : NTerm) {Γ : Sequent}
    (d : Derives B truth Γ (envEvalOracle (.all C) j W e))
    (h : Derives B truth Γ (graphAtom envConsPR [a,e] y)) :
    Derives B truth Γ (envEvalOracle C j W y) := by
  rw [oracleAllOuter] at d
  have q:=allElim a d
  rw [oracleAllOuterAt] at q
  have r:=allElim y q
  rw [oracleAllValueAt] at r
  exact impElim r h

def oracleAllIntro (C W : Formula) (j : Nat) (e : NTerm) {Γ : Sequent}
    (d : Derives B truth
      (graphAtom envConsPR [.var 1,(e.rename Nat.succ).rename Nat.succ] (.var 0)::
        (Γ.map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ))
      (envEvalOracle C j W.shiftParams.shiftParams (.var 0))) :
    Derives B truth Γ (envEvalOracle (.all C) j W e) := by
  rw [oracleAllOuter]
  apply allIntro
  apply allIntro
  exact impIntro d

#print axioms oracleAllRead
#print axioms oracleAllIntro
end ParameterFreeReaders.Buchholz.ID.ND
