import ParameterFreeReadersCoding.OracleTaskEntry
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom graphRename)
open Candidates (envConsPR shiftAssignment useSequent em shiftPredRename shiftPredAt shiftPredUnder)
open Candidates.ND (Derives hyp theoremIn andIntro andLeft andRight orLeft orRight orElim existsIntro existsElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def taskTotalFormula (eq oracle : Nat) (W : Formula) (F : Formula) (e : NTerm) : Formula :=
  .ex (taskSpec eq oracle W.shiftParams F (e.rename Nat.succ) (.var 0))

theorem taskTotalAt (eq oracle : Nat) (W : Formula) (F : Formula) (e z : NTerm) :
    (taskSpec eq oracle W.shiftParams F (e.rename Nat.succ) (.var 0)).at z=
      taskSpec eq oracle W F e z := by
  rw [Formula.at,taskSpecSubst,shiftCancel]
  have hW : W.shiftParams.subst (subLift (argSub z))=W := by
    rw [Formula.shiftParams,shiftPredRename]
    exact shiftPredAt _ _
  rw [hW]
  rfl

theorem taskTotalRename (eq oracle : Nat) (W : Formula) (F : Formula) (e : NTerm) (ρ : Nat→Nat) :
    (taskTotalFormula eq oracle W F e).rename ρ=
      taskTotalFormula eq oracle (W.rename (renLift ρ)) F (e.rename ρ) := by
  rw [Formula.rename_as_subst]
  simp only [taskTotalFormula,Formula.subst,taskSpecSubst,renameShiftSub]
  rw [Formula.shiftParams,shiftPredRename]
  have eW : (Candidates.shiftPred W).subst (subLift (subLift (NTerm.var ∘ ρ)))=
      (W.rename (renLift ρ)).shiftParams := by
    rw [Formula.shiftParams,shiftPredRename,Formula.rename_as_subst]
    have e : subLift (NTerm.var ∘ ρ)=NTerm.var ∘ renLift ρ := by funext i; cases i <;> rfl
    rw [←e]
    exact shiftPredUnder W (NTerm.var ∘ ρ)
  rw [eW,←NTerm.rename_as_subst]
  rfl

theorem envOracleEx (oracle : Nat) (W : Formula) (C : Formula) (e : NTerm) :
    envEvalOracle (.ex C) oracle W e=.ex (.ex (.conj
      (graphAtom envConsPR [.var 1,shiftT2 e] (.var 0))
      (envEvalOracle C oracle W.shiftParams.shiftParams (.var 0)))) := by
  rfl

theorem envOracleAll (oracle : Nat) (W : Formula) (C : Formula) (e : NTerm) :
    envEvalOracle (.all C) oracle W e=.all (.all (.disj
      (graphAtom envConsPR [.var 1,shiftT2 e] (.var 0)).neg
      (envEvalOracle C oracle W.shiftParams.shiftParams (.var 0)))) := by
  rfl

theorem envOracleDisj (oracle : Nat) (W : Formula) (A C : Formula) (e : NTerm) :
    envEvalOracle (.disj A C) oracle W e=.disj (envEvalOracle A oracle W e) (envEvalOracle C oracle W e) := rfl

theorem envOracleConj (oracle : Nat) (W : Formula) (A C : Formula) (e : NTerm) :
    envEvalOracle (.conj A C) oracle W e=.conj (envEvalOracle A oracle W e) (envEvalOracle C oracle W e) := rfl

def taskExInner (eq oracle : Nat) (W : Formula) (C : Formula) (e z a : NTerm) : Formula :=
  .ex (.conj (.arith eq [z.rename Nat.succ,(a.rename Nat.succ).succ] true)
    (.conj (graphAtom envConsPR [a.rename Nat.succ,e.rename Nat.succ] (.var 0))
      (envEvalOracle C oracle W.shiftParams (.var 0))))

theorem taskExAtA (eq oracle : Nat) (W : Formula) (C : Formula) (e z a : NTerm) :
    (Formula.ex (.conj (.arith eq [shiftT2 z,(.var 1 : NTerm).succ] true)
      (.conj (graphAtom envConsPR [.var 1,shiftT2 e] (.var 0))
        (envEvalOracle C oracle W.shiftParams.shiftParams (.var 0))))).at a =
      taskExInner eq oracle W C e z a := by
  simp only [Formula.at,Formula.subst,envEvalOracleSubst,graphSubst,List.map_cons,List.map_nil,
    shiftT2,renameShiftSub,shiftCancel]
  have eW : W.shiftParams.shiftParams.subst (subLift (subLift (argSub a)))=W.shiftParams := by
    simp only [Formula.shiftParams,shiftPredRename]
    change Candidates.paramSubst (Candidates.shiftPred (Candidates.shiftPred W)) (subLift (argSub a))=_
    rw [shiftPredUnder,shiftPredAt]
  rw [eW]
  rfl

theorem taskExAtEnv (eq oracle : Nat) (W : Formula) (C : Formula) (e z a e' : NTerm) :
    (Formula.conj (.arith eq [z.rename Nat.succ,(a.rename Nat.succ).succ] true)
      (.conj (graphAtom envConsPR [a.rename Nat.succ,e.rename Nat.succ] (.var 0))
        (envEvalOracle C oracle W.shiftParams (.var 0)))).at e' =
    .conj (.arith eq [z,a.succ] true) (.conj (graphAtom envConsPR [a,e] e') (envEvalOracle C oracle W e')) := by
  simp only [Formula.at,Formula.subst,envEvalOracleSubst,graphSubst,List.map_cons,List.map_nil,shiftCancel,NTerm.succ,NTerm.subst_add]
  have eW : W.shiftParams.subst (subLift (argSub e'))=W := by
    rw [Formula.shiftParams,shiftPredRename]
    exact shiftPredAt _ _
  rw [eW]
  rfl

def taskExIntro (eq oracle : Nat) (W : Formula) (C : Formula) (e z a e' : NTerm) (Γ : Sequent)
    (he : Derives B truth Γ (.arith eq [z,a.succ] true))
    (hg : Derives B truth Γ (graphAtom envConsPR [a,e] e'))
    (hd : Derives B truth Γ (envEvalOracle C oracle W e')) :
    Derives B truth Γ (taskActiveSpec eq oracle W (.ex C) e z) := by
  unfold taskActiveSpec
  apply existsIntro a
  rw [taskExAtA]
  unfold taskExInner
  apply existsIntro e'
  rw [taskExAtEnv]
  exact andIntro he (andIntro hg hd)

def taskTotalIntro (eq oracle : Nat) (W : Formula) (F : Formula) (e z : NTerm) (Γ : Sequent)
    (d : Derives B truth Γ (taskSpec eq oracle W F e z)) :
    Derives B truth Γ (taskTotalFormula eq oracle W F e) := by
  unfold taskTotalFormula
  apply existsIntro z
  rw [taskTotalAt]
  exact d

def taskExActiveTotal (eq oracle : Nat) (W : Formula) (C : Formula) (e : NTerm)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) :
    Derives B truth [envEvalOracle (.ex C) oracle W e] (taskTotalFormula eq oracle W (.ex C) e) := by
  let P:=envEvalOracle (.ex C) oracle W e
  let Γ:=[P]
  have hp : Derives B truth Γ P := hyp List.mem_cons_self
  unfold P at hp
  rw [envOracleEx] at hp
  apply existsElim hp
  rw [taskTotalRename]
  let W₁:=W.shiftParams
  let e₁:=e.rename Nat.succ
  let Γ₁:=(.ex (.conj (graphAtom envConsPR [.var 1,shiftT2 e] (.var 0))
    (envEvalOracle C oracle W₁.shiftParams (.var 0))))::Γ.map (Formula.rename Nat.succ)
  change Derives B truth Γ₁ (taskTotalFormula eq oracle W₁ (.ex C) e₁)
  apply existsElim (hyp List.mem_cons_self : Derives B truth Γ₁ (.ex (.conj (graphAtom envConsPR [.var 1,shiftT2 e] (.var 0)) (envEvalOracle C oracle W₁.shiftParams (.var 0)))))
  rw [taskTotalRename]
  let W₂:=W₁.shiftParams
  let e₂:=e₁.rename Nat.succ
  let a : NTerm:=.var 1
  let e' : NTerm:=.var 0
  let G:=graphAtom envConsPR [a,e₂] e'
  let S:=envEvalOracle C oracle W₂ e'
  let Δ:=(Formula.conj G S)::(Γ₁.map (Formula.rename Nat.succ))
  change Derives B truth Δ (taskTotalFormula eq oracle W₂ (.ex C) e₂)
  apply taskTotalIntro _ _ _ _ _ a.succ
  unfold taskSpec
  apply orRight
  apply taskExIntro _ _ _ _ _ _ a e'
  · exact theoremIn (.arithmetic eq [a.succ,a.succ] true (fun _=>(hEq _ _).mpr rfl))
  · exact andLeft (hyp List.mem_cons_self)
  · exact andRight (hyp List.mem_cons_self)

/-- Every fixed finite local formula has a valid arithmetic entry.
No oracle-choice axiom is used: disjunction and existential cases
choose precisely a witness already present in the source proof. -/
def taskTotal (eq oracle : Nat) (W : Formula) (F : Formula) (e : NTerm)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) :
    StandardProof B truth [taskTotalFormula eq oracle W F e] := by
  change Derives B truth [] (taskTotalFormula eq oracle W F e)
  let P:=envEvalOracle F oracle W e
  apply orElim (em [] P)
  · cases F with
    | arith | row | conj | all=>
      apply taskTotalIntro _ _ _ _ _ (.num 1)
      unfold taskSpec
      apply orRight
      exact andIntro (numEqProof _ hEq _ _) (hyp List.mem_cons_self)
    | disj A C=>
      unfold P
      rw [envOracleDisj]
      apply orElim (hyp List.mem_cons_self)
      · apply taskTotalIntro _ _ _ _ _ (.num 1)
        unfold taskSpec taskActiveSpec
        exact orRight (orLeft (andIntro (numEqProof _ hEq _ _) (hyp List.mem_cons_self)))
      · apply taskTotalIntro _ _ _ _ _ (.num 2)
        unfold taskSpec taskActiveSpec
        exact orRight (orRight (andIntro (numEqProof _ hEq _ _) (hyp List.mem_cons_self)))
    | ex C=>exact taskExActiveTotal eq oracle W C e hEq
  · apply taskTotalIntro _ _ _ _ _ (.num 0)
    unfold taskSpec
    exact orLeft (andIntro (numEqProof _ hEq _ _) (hyp List.mem_cons_self))

#print axioms taskTotal
end ParameterFreeReaders.Buchholz.ID.ND
