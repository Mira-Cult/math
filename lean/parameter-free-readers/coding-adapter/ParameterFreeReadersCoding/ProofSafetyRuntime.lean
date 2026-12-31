import ParameterFreeReadersCoding.ProofSafetyPR
import ParameterFreeReadersCoding.CandidateDraw
import ParameterFreeReadersCoding.GuardedGraphSource
import ParameterFreeReadersCoding.AppSourceTransitions
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ParameterFreeReaders.Buchholz.ID.Candidates
@[local simp] theorem renameVarSafety (f : Nat→Nat) (a : Nat) : (NTerm.var a).rename f=.var (f a) := rfl
@[local simp] theorem renameNumSafety (f : Nat→Nat) (a : Nat) : (NTerm.num a).rename f=.num a := rfl
@[local simp] theorem rename2Safety (a : NTerm) :
  (a.rename Nat.succ).rename Nat.succ=a.rename (fun n=>n+2) := by cases a <;> rfl
@[local simp] theorem rename3Safety (a : NTerm) :
  (a.rename (fun n=>n+2)).rename Nat.succ=a.rename (fun n=>n+3) := by cases a <;> rfl
attribute [local simp] Formula.rename NTerm.rename_comp Nat.succ_eq_add_one
attribute [local simp] graphOK_shift graphBadBodyAt Guard.shift Guard.falseLit Guard.literal goodNatRename retOK_rename
derive_safety backwardGraph
attribute [simp] backwardGraph_safe
derive_safety backwardGraphGuarded
attribute [simp] backwardGraphGuarded_safe
derive_safety terminalGraph
attribute [simp] terminalGraph_safe
derive_safety terminalDone
attribute [simp] terminalDone_safe
derive_safety numeralBack
attribute [simp] numeralBack_safe
derive_safety drawBackGraph
attribute [simp] drawBackGraph_safe
derive_safety retValueClause
attribute [simp] retValueClause_safe
derive_safety retGraphClause
attribute [simp] retGraphClause_safe
section
attribute [local simp] Formula.at Formula.subst retOK_subst
@[local simp] theorem graphBadBodySubSafety (i sym : Nat) (args : List NTerm) (t : NTerm) :
    (graphBadBody i sym args).subst (argSub t)=.conj (.arith sym (args++[t]) true) (.row i t false) := graphBadBodyAt i sym args t
@[local simp] theorem renameShift3Sub (k : NTerm) :
    (k.rename (fun n=>n+3)).subst (argSub (.var 0))=k.rename (fun n=>n+2) := by
  cases k <;> rfl
@[local simp] theorem subVarZeroSafety : (NTerm.var 0).subst (argSub (.var 0))=.var 0 := rfl
derive_safety goodToNumReturn
attribute [simp] goodToNumReturn_safe
end
derive_safety drawFundamental
attribute [simp] drawFundamental_safe
derive_safety appEvalBack
attribute [simp] appEvalBack_safe
derive_safety appArgBack
attribute [simp] appArgBack_safe
derive_safety appFnBack
attribute [simp] appFnBack_safe
end ParameterFreeReaders.Buchholz.ID.Candidates
