import ParameterFreeReadersCoding.RawRuntimeClauses
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders.Numeric Aperture.Bridge Aperture.Code Aperture.KB

theorem primEvalRaw (p : PR 3) (c t u e k d : Nat) :
    test (runtimePR p) (pack [0,pack [8,c,t,u],e,k]) d =
      if d=0 then pack [0,t,e,pack [9,c,u,e,k]]+1 else 0 := by
  change (runtimePR p).eval (cons (pack [0,pack [8,c,t,u],e,k]) (cons d Fin.elim0))=_
  by_cases hd : d=0
  · simp [runtimePR,runEq,constantEval,tag,fieldEval,unpack_pack,runChoose,hd,switchEval,evalPR,runInc]
  · simp [runtimePR,runEq,constantEval,tag,fieldEval,unpack_pack,runChoose,hd]

theorem primLeftRaw (p : PR 3) (c v u e k d : Nat) :
    test (runtimePR p) (pack [1,v,pack [9,c,u,e,k]]) d =
      if d=0 ∧ ((unpack v)[0]?).getD 0=0 then
        pack [0,u,e,pack [10,c,((unpack v)[1]?).getD 0,k]]+1 else 0 := by
  change (runtimePR p).eval (cons (pack [1,v,pack [9,c,u,e,k]]) (cons d Fin.elim0))=_
  by_cases hd : d=0
  · simp [runtimePR,runEq,tag,fieldEval,unpack_pack,runChoose,hd,switchEval,evalPR,runInc]
  · simp [runtimePR,runEq,tag,fieldEval,unpack_pack,runChoose,hd]

theorem primRightRaw (p : PR 3) (c v w k d : Nat) :
    test (runtimePR p) (pack [1,w,pack [10,c,((unpack v)[1]?).getD 0,k]]) d =
      if d=0 ∧ ((unpack w)[0]?).getD 0=0 then
        pack [1,pack [0,dispatch p c (((unpack v)[1]?).getD 0) (((unpack w)[1]?).getD 0)],k]+1 else 0 := by
  change (runtimePR p).eval (cons (pack [1,w,pack [10,c,((unpack v)[1]?).getD 0,k]]) (cons d Fin.elim0))=_
  by_cases hd : d=0
  · simp [runtimePR,runEq,tag,fieldEval,unpack_pack,runChoose,hd,switchEval,retPR,numPR,runInc,runThree,dispatch]
  · simp [runtimePR,runEq,tag,fieldEval,unpack_pack,runChoose,hd]

#print axioms primEvalRaw
#print axioms primLeftRaw
#print axioms primRightRaw
end ParameterFreeReaders.Buchholz.ID.Candidates
