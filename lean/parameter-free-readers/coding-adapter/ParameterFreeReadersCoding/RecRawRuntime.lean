import ParameterFreeReadersCoding.RawRuntimeClauses
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders.Numeric Aperture.Bridge Aperture.Code Aperture.KB

theorem recEvalRaw (p : PR 3) (n z s e k d : Nat) :
    test (runtimePR p) (pack [0,pack [7,n,z,s],e,k]) d =
      if d=0 then pack [0,n,e,pack [4,z,s,e,k]]+1 else 0 := by
  change (runtimePR p).eval (cons (pack [0,pack [7,n,z,s],e,k]) (cons d Fin.elim0))=_
  by_cases hd : d=0
  · simp [runtimePR,runEq,constantEval,tag,fieldEval,unpack_pack,runChoose,hd,switchEval,evalPR,runInc]
  · simp [runtimePR,runEq,constantEval,tag,fieldEval,unpack_pack,runChoose,hd]

theorem recNRaw (p : PR 3) (n z s e k d : Nat) :
    test (runtimePR p) (pack [1,pack [0,n],pack [4,z,s,e,k]]) d =
      if d=0 then pack [0,z,e,pack [5,n,s,e,k]]+1 else 0 := by
  change (runtimePR p).eval (cons (pack [1,pack [0,n],pack [4,z,s,e,k]]) (cons d Fin.elim0))=_
  by_cases hd : d=0
  · simp [runtimePR,runEq,constantEval,tag,fieldEval,unpack_pack,runChoose,hd,switchEval,evalPR,runInc]
  · simp [runtimePR,runEq,tag,fieldEval,unpack_pack,runChoose,hd]

theorem recZRaw (p : PR 3) (v n s e k d : Nat) :
    test (runtimePR p) (pack [1,v,pack [5,n,s,e,k]]) d =
      if d=0 then pack [0,s,e,pack [6,n,v,k]]+1 else 0 := by
  change (runtimePR p).eval (cons (pack [1,v,pack [5,n,s,e,k]]) (cons d Fin.elim0))=_
  by_cases hd : d=0
  · simp [runtimePR,runEq,tag,fieldEval,unpack_pack,runChoose,hd,switchEval,evalPR,runInc]
  · simp [runtimePR,runEq,tag,fieldEval,unpack_pack,runChoose,hd]

theorem recSRaw (p : PR 3) (f n z k d : Nat) :
    test (runtimePR p) (pack [1,f,pack [6,n,z,k]]) d =
      if d=0 then pack [3,0,n,z,f,k]+1 else 0 := by
  change (runtimePR p).eval (cons (pack [1,f,pack [6,n,z,k]]) (cons d Fin.elim0))=_
  by_cases hd : d=0
  · simp [runtimePR,runEq,tag,fieldEval,unpack_pack,runChoose,hd,switchEval,loopPR,runInc]
  · simp [runtimePR,runEq,tag,fieldEval,unpack_pack,runChoose,hd]

theorem loopZeroRaw (p : PR 3) (i z f k d : Nat) :
    test (runtimePR p) (pack [3,i,0,z,f,k]) d =
      if d=0 then pack [1,z,k]+1 else 0 := by
  change (runtimePR p).eval (cons (pack [3,i,0,z,f,k]) (cons d Fin.elim0))=_
  by_cases hd : d=0
  · simp [runtimePR,runEq,tag,fieldEval,unpack_pack,runChoose,hd,switchEval,retPR,runInc]
  · simp [runtimePR,runEq,tag,fieldEval,unpack_pack,runChoose,hd]

theorem loopSuccRaw (p : PR 3) (i n z f k d : Nat) :
    test (runtimePR p) (pack [3,i,n+1,z,f,k]) d =
      if d=0 then pack [2,f,pack [0,i],pack [7,i,n,z,f,k]]+1 else 0 := by
  change (runtimePR p).eval (cons (pack [3,i,n+1,z,f,k]) (cons d Fin.elim0))=_
  by_cases hd : d=0
  · simp [runtimePR,runEq,tag,fieldEval,unpack_pack,runChoose,hd,switchEval,callPR,numPR,runInc,runOne,runPred]
  · simp [runtimePR,runEq,tag,fieldEval,unpack_pack,runChoose,hd]

theorem recAtRaw (p : PR 3) (g i n z f k d : Nat) :
    test (runtimePR p) (pack [1,g,pack [7,i,n,z,f,k]]) d =
      if d=0 then pack [2,g,z,pack [8,i,n,f,k]]+1 else 0 := by
  change (runtimePR p).eval (cons (pack [1,g,pack [7,i,n,z,f,k]]) (cons d Fin.elim0))=_
  by_cases hd : d=0
  · simp [runtimePR,runEq,tag,fieldEval,unpack_pack,runChoose,hd,switchEval,callPR,runInc]
  · simp [runtimePR,runEq,tag,fieldEval,unpack_pack,runChoose,hd]

theorem recNextRaw (p : PR 3) (z i n f k d : Nat) :
    test (runtimePR p) (pack [1,z,pack [8,i,n,f,k]]) d =
      if d=0 then pack [3,i+1,n,z,f,k]+1 else 0 := by
  change (runtimePR p).eval (cons (pack [1,z,pack [8,i,n,f,k]]) (cons d Fin.elim0))=_
  by_cases hd : d=0
  · simp [runtimePR,runEq,tag,fieldEval,unpack_pack,runChoose,hd,switchEval,loopPR,runInc]
  · simp [runtimePR,runEq,tag,fieldEval,unpack_pack,runChoose,hd]

#print axioms recEvalRaw
#print axioms recNRaw
#print axioms recZRaw
#print axioms recSRaw
#print axioms loopZeroRaw
#print axioms loopSuccRaw
#print axioms recAtRaw
#print axioms recNextRaw

end ParameterFreeReaders.Buchholz.ID.Candidates
