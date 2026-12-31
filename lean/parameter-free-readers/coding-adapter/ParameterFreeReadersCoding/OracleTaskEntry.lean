import ParameterFreeReadersCoding.OracleTaskSyntax
import ParameterFreeReadersCoding.OracleTemplateReplace
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom)
open Candidates (envConsPR shiftAssignment useSequent em shiftPredRename shiftPredUnder shiftPredAt)
open Candidates.ND (Derives hyp theoremIn andIntro andLeft andRight orLeft orRight orElim contradiction existsIntro existsElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def taskActiveSpec (eq oracle : Nat) (W : Formula) (F : Formula) (e z : NTerm) : Formula :=
  match F with
  | .disj A C=>.disj (.conj (.arith eq [z,.num 1] true) (envEvalOracle A oracle W e))
      (.conj (.arith eq [z,.num 2] true) (envEvalOracle C oracle W e))
  | .ex C=>.ex (.ex (.conj (.arith eq [shiftT2 z,(.var 1 : NTerm).succ] true)
      (.conj (graphAtom envConsPR [.var 1,shiftT2 e] (.var 0))
        (envEvalOracle C oracle W.shiftParams.shiftParams (.var 0)))))
  | _=>.conj (.arith eq [z,.num 1] true) (envEvalOracle F oracle W e)

def taskSpec (eq oracle : Nat) (W : Formula) (F : Formula) (e z : NTerm) : Formula :=
  .disj (.conj (.arith eq [z,.num 0] true) (envEvalOracle F oracle W e).neg)
    (taskActiveSpec eq oracle W F e z)

def bitSpec (eq : Nat) (W : Formula) (e z : NTerm) : Formula :=
  .disj (.conj (.arith eq [z,.num 0] true) (W.at e).neg)
    (.conj (.arith eq [z,.num 1] true) (W.at e))

theorem taskActiveSubst (eq oracle : Nat) (W : Formula) (F : Formula) (e z : NTerm) (σ : Nat→NTerm) :
    (taskActiveSpec eq oracle W F e z).subst σ=
      taskActiveSpec eq oracle (W.subst (subLift σ)) F (e.subst σ) (z.subst σ) := by
  cases F <;> simp only [taskActiveSpec,Formula.subst,List.map_cons,List.map_nil,envEvalOracleSubst] <;> try rfl
  -- The selected existential witness extends the environment but not
  -- the ambient parameters of the external unary oracle.
  simp only [graphSubst,List.map_cons,List.map_nil,shiftT2Lift]
  have eW : W.shiftParams.shiftParams.subst (subLift (subLift (subLift σ)))=
      (W.subst (subLift σ)).shiftParams.shiftParams := by
    simp only [Formula.shiftParams,shiftPredRename]
    change Candidates.paramSubst (Candidates.shiftPred (Candidates.shiftPred W)) (subLift (subLift σ))=_
    rw [shiftPredUnder,shiftPredUnder]
    rfl
  rw [eW]
  rfl

theorem taskSpecSubst (eq oracle : Nat) (W : Formula) (F : Formula) (e z : NTerm) (σ : Nat→NTerm) :
    (taskSpec eq oracle W F e z).subst σ =
      taskSpec eq oracle (W.subst (subLift σ)) F (e.subst σ) (z.subst σ) := by
  simp only [taskSpec,Formula.subst,Formula.neg_subst,List.map_cons,List.map_nil,envEvalOracleSubst,taskActiveSubst]
  rfl

theorem bitSpecSubst (eq : Nat) (W : Formula) (e z : NTerm) (σ : Nat→NTerm) :
    (bitSpec eq W e z).subst σ=bitSpec eq (W.subst (subLift σ)) (e.subst σ) (z.subst σ) := by
  simp only [bitSpec,Formula.subst,Formula.neg_subst,List.map_cons,List.map_nil,Formula.at_subst]
  rfl

def numEqProof (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (n : Nat) (Γ : Sequent) :
    Derives B truth Γ (.arith eq [.num n,.num n] true) :=
  theoremIn (.arithmetic eq [_,_] true (fun _=>(hEq _ _).mpr rfl))

def activeFromEqNum (lt eq : Nat) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (v a : NTerm) :
    StandardProof B truth [active lt v,.arith eq [v,a.succ] false] := by
  apply guardedArithmetic [⟨eq,[v,a.succ],true⟩] ⟨lt,[.num 0,v],true⟩
  intro e h
  have he:=(hEq _ _).mp (h _ List.mem_cons_self)
  apply (hLt _ _).mpr
  change 0<v.eval e
  rw [he,NTerm.succ,NTerm.eval_add]
  omega

def activeNotZero (lt eq : Nat) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (v : NTerm) :
    StandardProof B truth [(active lt v).neg,.arith eq [v,.num 0] false] := by
  apply guardedArithmetic [⟨eq,[v,.num 0],true⟩] ⟨lt,[.num 0,v],false⟩
  intro e h
  have he:=(hEq _ _).mp (h _ List.mem_cons_self)
  change truth lt [0,v.eval e]=false
  rw [he]
  change truth lt [0,0]=false
  cases hh:truth lt [0,0] with
  | false=>rfl
  | true=>exact False.elim (Nat.lt_irrefl 0 ((hLt _ _).mp hh))

def bitTotal (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (W : Formula) (e : NTerm) :
    StandardProof B truth [.ex (bitSpec eq W.shiftParams (e.rename Nat.succ) (.var 0))] := by
  change Derives B truth [] (.ex (bitSpec eq W.shiftParams (e.rename Nat.succ) (.var 0)))
  let P:=W.at e
  apply orElim (em [] P)
  · apply existsIntro (.num 1)
    rw [Formula.at,bitSpecSubst,shiftCancel]
    have hW : W.shiftParams.subst (subLift (argSub (.num 1)))=W := by
      rw [Formula.shiftParams,shiftPredRename]
      exact shiftPredAt _ _
    rw [hW]
    change Derives B truth [P] (bitSpec eq W e (.num 1))
    exact orRight (andIntro (numEqProof _ hEq _ _) (hyp List.mem_cons_self))
  · apply existsIntro (.num 0)
    rw [Formula.at,bitSpecSubst,shiftCancel]
    have hW : W.shiftParams.subst (subLift (argSub (.num 0)))=W := by
      rw [Formula.shiftParams,shiftPredRename]
      exact shiftPredAt _ _
    rw [hW]
    change Derives B truth [P.neg] (bitSpec eq W e (.num 0))
    exact orLeft (andIntro (numEqProof _ hEq _ _) (hyp List.mem_cons_self))

#print axioms taskSpecSubst
#print axioms bitTotal
end ParameterFreeReaders.Buchholz.ID.ND
