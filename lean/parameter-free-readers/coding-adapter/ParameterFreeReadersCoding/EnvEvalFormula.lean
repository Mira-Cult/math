import ParameterFreeReadersCoding.OracleEnvRules
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric
open PRSource (graphAtom graphBody graphRename graphAt NTerm.shiftAt)
open Candidates (envConsPR)

/-- A fixed literal's head. Row atoms use the singleton argument list;
no arithmetic truth predicate for arbitrary formulas is introduced. -/
inductive EnvLiteral where
  | arith (symbol : Nat)
  | row (index : Nat)

def EnvLiteral.form : EnvLiteral→Bool→List NTerm→Formula
  | .arith s,b,args=>.arith s args b
  | .row i,b,args=>.row i (args.headD (.num 0)) b

theorem EnvLiteral.formNeg (l : EnvLiteral) (b : Bool) (args : List NTerm) :
    (l.form b args).neg=l.form (!b) args := by cases l <;> rfl

theorem EnvLiteral.formSubst (l : EnvLiteral) (b : Bool) (args : List NTerm) (σ : Nat→NTerm) :
    (l.form b args).subst σ=l.form b (args.map (NTerm.subst σ)) := by
  cases l with
  | arith=>rfl
  | row=>cases args <;> rfl

/-- Evaluate a fixed finite list of original numerical terms in a
packed environment. Positive atoms introduce the unique graph value
existentially; negative atoms use the exact dual universal implication. -/
def envBind (l : EnvLiteral) (b : Bool) : List NTerm→NTerm→List NTerm→Formula
  | [],_,acc=>l.form b acc
  | t::ts,e,acc=>
    let graph:=graphBody (envTermPR t) [e]
    let rest:=envBind l b ts (e.rename Nat.succ) (acc.map (NTerm.rename Nat.succ)++[.var 0])
    if b then .ex (.conj graph rest) else .all (.disj graph.neg rest)

theorem envBindNeg (l : EnvLiteral) (b : Bool) (ts : List NTerm) (e : NTerm) (acc : List NTerm) :
    (envBind l b ts e acc).neg=envBind l (!b) ts e acc := by
  induction ts generalizing e acc with
  | nil=>exact l.formNeg b acc
  | cons t ts ih=>cases b <;> simp [envBind,Formula.neg,Formula.neg_neg,ih]

/-- Formula translation from a fixed numerical environment. Quantified
variables extend the packed environment using precisely the same PR
cons graph as the runtime code. The local formula, not its code, is
recursed over. -/
def envEval : Formula→NTerm→Formula
  | .arith s args b,e=>envBind (.arith s) b args e []
  | .row i t b,e=>envBind (.row i) b [t] e []
  | .conj P Q,e=>.conj (envEval P e) (envEval Q e)
  | .disj P Q,e=>.disj (envEval P e) (envEval Q e)
  | .all P,e=>.all (.all (.disj (graphAtom envConsPR [.var 1,(e.rename Nat.succ).rename Nat.succ] (.var 0)).neg (envEval P (.var 0))))
  | .ex P,e=>.ex (.ex (.conj (graphAtom envConsPR [.var 1,(e.rename Nat.succ).rename Nat.succ] (.var 0)) (envEval P (.var 0))))

theorem envEvalNeg (F : Formula) (e : NTerm) : (envEval F e).neg=envEval F.neg e := by
  induction F generalizing e with
  | arith | row=>apply envBindNeg
  | conj P Q ihP ihQ | disj P Q ihP ihQ=>simp only [envEval,Formula.neg,ihP,ihQ]
  | all P ih | ex P ih=>simp only [envEval,Formula.neg,Formula.neg_neg,ih]

theorem graphAtomSubstEnv {n : Nat} (p : PR n) (xs : List NTerm) (v : NTerm) (σ : Nat→NTerm) :
    (graphAtom p xs v).subst σ=graphAtom p (xs.map (NTerm.subst σ)) (v.subst σ) := rfl
private theorem substLiftZero (σ : Nat→NTerm) : (NTerm.var 0).subst (subLift σ)=.var 0 := rfl
private theorem substLiftTwiceOne (σ : Nat→NTerm) : (NTerm.var 1).subst (subLift (subLift σ))=.var 1 := rfl
private theorem graphBodySubstEnv {n : Nat} (p : PR n) (xs : List NTerm) (σ : Nat→NTerm) :
    (graphBody p xs).subst (subLift σ)=graphBody p (xs.map (NTerm.subst σ)) := by
  simp only [graphBody,graphAtomSubstEnv,List.map_map,Function.comp_def,renameShiftSub,substLiftZero]
/-- Only the external packed environment and previously evaluated
arguments contain ambient variables. Numerals/variables occurring in
the original list of terms are coordinates of that environment. -/
theorem envBindSubst (l : EnvLiteral) (b : Bool) (ts : List NTerm) (e : NTerm) (acc : List NTerm) (σ : Nat→NTerm) :
    (envBind l b ts e acc).subst σ=envBind l b ts (e.subst σ) (acc.map (NTerm.subst σ)) := by
  induction ts generalizing e acc σ with
  | nil=>exact l.formSubst b acc σ
  | cons t ts ih=>
    have he := renameShiftSub e σ
    have ha : ((acc.map (NTerm.rename Nat.succ)++[NTerm.var 0]).map (NTerm.subst (subLift σ)))=
        ((acc.map (NTerm.subst σ)).map (NTerm.rename Nat.succ)++[.var 0]) := by
      simp only [List.map_append,List.map_map,List.map_cons,List.map_nil,Function.comp_def,renameShiftSub,substLiftZero]
    cases b <;> simp only [envBind,Bool.false_eq_true,↓reduceIte,Formula.subst,Formula.neg_subst,ih,he,ha,graphBodySubstEnv,List.map_cons,List.map_nil]

theorem envEvalSubst (F : Formula) (e : NTerm) (σ : Nat→NTerm) :
    (envEval F e).subst σ=envEval F (e.subst σ) := by
  induction F generalizing e σ with
  | arith | row=>exact envBindSubst _ _ _ _ [] σ
  | conj P Q ihP ihQ | disj P Q ihP ihQ=>simp only [envEval,Formula.subst,ihP,ihQ]
  | all P ih | ex P ih=>
    simp only [envEval,Formula.subst,Formula.neg_subst,ih,graphAtomSubstEnv,List.map_cons,List.map_nil,substLiftZero,substLiftTwiceOne,renameShiftSub]

theorem envEvalRename (F : Formula) (e : NTerm) (r : Nat→Nat) :
    (envEval F e).rename r=envEval F (e.rename r) := by
  rw [Formula.rename_as_subst,envEvalSubst,NTerm.rename_as_subst]

/-- The finite list of exact lookup formulas for the original free
indices of a fixed formula. It is explicit source syntax, not an
assumption of semantic satisfaction. -/
def envRoster (xs : List Nat) (e : NTerm) (σ : Nat→NTerm) : Sequent :=
  xs.map (fun i=>graphAtom pathLookupPR [e,.num i] (σ i))

theorem envRosterRename (xs : List Nat) (e : NTerm) (σ : Nat→NTerm) (r : Nat→Nat) :
    (envRoster xs e σ).map (Formula.rename r)=envRoster xs (e.rename r) (fun i=>(σ i).rename r) := by
  simp only [envRoster,List.map_map,Function.comp_def,graphRename,List.map_cons,List.map_nil,NTerm.rename]

#print axioms envEvalNeg
#print axioms envEvalSubst
#print axioms envEvalRename
end ParameterFreeReaders.Buchholz.ID.ND
