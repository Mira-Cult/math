import ParameterFreeReadersCoding.CandidateRuntimeCode
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders.Numeric Aperture.Bridge Aperture.Code Aperture.KB

/-- Terminal stack, arbitrary raw value and label. This is checked on
the literal PR evaluator, not only a typed execution. -/
theorem terminalRaw (p : PR 3) (v d : Nat) :
    test (runtimePR p) (pack [1,v,pack [0]]) d=0 := by
  change (runtimePR p).eval (cons (pack [1,v,pack [0]]) (cons d Fin.elim0))=0
  by_cases hd : d=0
  · simp [runtimePR,runEq,tag,fieldEval,unpack_pack,runChoose,hd,switchEval]
  · simp [runtimePR,runEq,tag,fieldEval,unpack_pack,runChoose,hd]

/-- Numeral evaluation, all raw environment/stack codes. Only the
literal private label zero returns the constructor value. -/
theorem numeralEvalRaw (p : PR 3) (n e k d : Nat) :
    test (runtimePR p) (pack [0,pack [1,n],e,k]) d=
      if d=0 then pack [1,pack [0,n],k]+1 else 0 := by
  change (runtimePR p).eval (cons (pack [0,pack [1,n],e,k]) (cons d Fin.elim0))=_
  by_cases hd : d=0
  · simp [runtimePR,runEq,constantEval,tag,fieldEval,unpack_pack,runChoose,hd,switchEval,retPR,numPR,runInc]
  · simp [runtimePR,runEq,constantEval,tag,fieldEval,unpack_pack,runChoose,hd]

/-- Drawing a reply, all raw environment/stack codes. -/
theorem drawEvalRaw (p : PR 3) (e k d : Nat) :
    test (runtimePR p) (pack [0,pack [6],e,k]) d=pack [1,pack [0,d],k]+1 := by
  change (runtimePR p).eval (cons (pack [0,pack [6],e,k]) (cons d Fin.elim0))=_
  simp [runtimePR,runEq,constantEval,tag,fieldEval,unpack_pack,switchEval,retPR,numPR,runInc]

/-- The three actual CEK application transitions, on arbitrary
numerical value, environment and stack codes. -/
theorem appEvalRaw (p : PR 3) (f x e k d : Nat) :
    test (runtimePR p) (pack [0,pack [3,f,x],e,k]) d=
      if d=0 then pack [0,f,e,pack [1,x,e,k]]+1 else 0 := by
  change (runtimePR p).eval (cons (pack [0,pack [3,f,x],e,k]) (cons d Fin.elim0))=_
  by_cases hd : d=0
  · simp [runtimePR,runEq,constantEval,tag,fieldEval,unpack_pack,runChoose,hd,switchEval,evalPR,runInc]
  · simp [runtimePR,runEq,constantEval,tag,fieldEval,unpack_pack,runChoose,hd]

theorem appArgRaw (p : PR 3) (v x e k d : Nat) :
    test (runtimePR p) (pack [1,v,pack [1,x,e,k]]) d=
      if d=0 then pack [0,x,e,pack [2,v,k]]+1 else 0 := by
  change (runtimePR p).eval (cons (pack [1,v,pack [1,x,e,k]]) (cons d Fin.elim0))=_
  by_cases hd : d=0
  · simp [runtimePR,runEq,tag,fieldEval,unpack_pack,runChoose,hd,switchEval,evalPR,runInc]
  · simp [runtimePR,runEq,tag,fieldEval,unpack_pack,runChoose,hd]

theorem appFnRaw (p : PR 3) (v a k d : Nat) :
    test (runtimePR p) (pack [1,a,pack [2,v,k]]) d=
      if d=0 then pack [2,v,a,k]+1 else 0 := by
  change (runtimePR p).eval (cons (pack [1,a,pack [2,v,k]]) (cons d Fin.elim0))=_
  by_cases hd : d=0
  · simp [runtimePR,runEq,tag,fieldEval,unpack_pack,runChoose,hd,switchEval,callPR,runInc]
  · simp [runtimePR,runEq,tag,fieldEval,unpack_pack,runChoose,hd]

theorem lamEvalRaw (p : PR 3) (t e k d : Nat) :
    test (runtimePR p) (pack [0,pack [2,t],e,k]) d=
      if d=0 then pack [1,pack [1,t,e],k]+1 else 0 := by
  change (runtimePR p).eval (cons (pack [0,pack [2,t],e,k]) (cons d Fin.elim0))=_
  by_cases hd : d=0
  · simp [runtimePR,runEq,constantEval,tag,fieldEval,unpack_pack,runChoose,hd,switchEval,retPR,runInc]
  · simp [runtimePR,runEq,constantEval,tag,fieldEval,unpack_pack,runChoose,hd]

theorem lamCallRaw (p : PR 3) (t e a k d : Nat) :
    test (runtimePR p) (pack [2,pack [1,t,e],a,k]) d=
      if d=0 then pack [0,t,Aperture.Batch.encode a e+1,k]+1 else 0 := by
  change (runtimePR p).eval (cons (pack [2,pack [1,t,e],a,k]) (cons d Fin.elim0))=_
  by_cases hd : d=0
  · simp [runtimePR,runEq,constantEval,tag,fieldEval,unpack_pack,runChoose,hd,switchEval,evalPR,runInc,runPair]
  · simp [runtimePR,runEq,tag,fieldEval,unpack_pack,runChoose,hd]

theorem varEvalRawNonzero (p : PR 3) (j e k d c : Nat) :
    test (runtimePR p) (pack [0,pack [0,j],e,k]) d=c+1 →
      c=pack [1,((unpack e)[j]?).getD 0,k] := by
  change (runtimePR p).eval (cons (pack [0,pack [0,j],e,k]) (cons d Fin.elim0))=_ → _
  by_cases hd : d=0
  · simp only [runtimePR,runEq,constantEval,tag,fieldEval,runChoose,hd,switchEval,retPR]
    simp [unpack_pack]
    simp [switchEval,fieldEval,unpack_pack,runChoose,runInc,runTwo,runHd]
    have hv := fieldEval j (.proj 0 : PR 1) (cons e Fin.elim0)
    unfold field at hv
    rw [runHd,runTwo,constantEval] at hv
    change (Aperture.Batch.decode (test (iterate tails) j e-1)).1=((unpack e)[j]?).getD 0 at hv
    rw [hv]
    split <;> omega
  · simp [runtimePR,runEq,constantEval,tag,fieldEval,unpack_pack,runChoose,hd]

#print axioms terminalRaw
#print axioms numeralEvalRaw
#print axioms drawEvalRaw
end ParameterFreeReaders.Buchholz.ID.Candidates
