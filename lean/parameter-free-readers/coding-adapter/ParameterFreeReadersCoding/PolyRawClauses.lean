import ParameterFreeReadersCoding.RawRuntimeClauses
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders.Numeric Aperture.Bridge Aperture.Code Aperture.KB

theorem genEvalRaw (p : PR 3) (t e k d : Nat) :
    test (runtimePR p) (pack [0,pack [4,t],e,k]) d=
      if d=0 then pack [1,pack [2,t,e],k]+1 else 0 := by
  change (runtimePR p).eval (cons (pack [0,pack [4,t],e,k]) (cons d Fin.elim0))=_
  by_cases hd : d=0
  · simp [runtimePR,runEq,constantEval,tag,fieldEval,unpack_pack,runChoose,hd,switchEval,retPR,runInc]
  · simp [runtimePR,runEq,constantEval,tag,fieldEval,unpack_pack,runChoose,hd]

theorem specEvalRaw (p : PR 3) (t e k d : Nat) :
    test (runtimePR p) (pack [0,pack [5,t],e,k]) d=
      if d=0 then pack [0,t,e,pack [3,k]]+1 else 0 := by
  change (runtimePR p).eval (cons (pack [0,pack [5,t],e,k]) (cons d Fin.elim0))=_
  by_cases hd : d=0
  · simp [runtimePR,runEq,constantEval,tag,fieldEval,unpack_pack,runChoose,hd,switchEval,evalPR,runInc]
  · simp [runtimePR,runEq,constantEval,tag,fieldEval,unpack_pack,runChoose,hd]

theorem openReturnRaw (p : PR 3) (v k d : Nat) :
    test (runtimePR p) (pack [1,v,pack [3,k]]) d=
      if d=0 ∧ ((unpack v)[0]?).getD 0=2 then
        pack [0,((unpack v)[1]?).getD 0,((unpack v)[2]?).getD 0,k]+1 else 0 := by
  change (runtimePR p).eval (cons (pack [1,v,pack [3,k]]) (cons d Fin.elim0))=_
  by_cases hd : d=0
  · simp [runtimePR,runEq,tag,fieldEval,unpack_pack,runChoose,hd,switchEval,evalPR,runInc]
  · simp [runtimePR,runEq,tag,fieldEval,unpack_pack,runChoose,hd]

#print axioms genEvalRaw
#print axioms specEvalRaw
#print axioms openReturnRaw
end ParameterFreeReaders.Buchholz.ID.Candidates
