import OrdinalAnalysisAdaptersOrbitPositions436.UniformNormalization
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1100000
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code uncode code_uncode uncode_code)

def collapseSeedNum {I:Index}(C:CoherentTags I)(n:Nat):Nat:=
  if n=0 then 2 else
    let a:=n-1
    if legalNum I.valid I.before a then
      let d:=domainNum C a
      if d=1 then uniformBranchNum C a 0+4 else
      if d=2 then 2 else 1
    else 1

theorem collapseSeedNumComp {I:Index}(C:CoherentTags I)(U:UniformTags C)(R:RecursiveIndex I):
    Computable (collapseSeedNum C):=by
  have hlegal:=(legalNumComp R.validComp R.beforeComp).comp predComp
  have hdom:=(domainNumComp C U R).comp predComp
  have hbranch:Computable (fun n=>uniformBranchNum C (n-1) 0):=
    (uniformBranchNumComp C U R).comp predComp (Computable.const 0)
  have plus4:Computable (fun n=>uniformBranchNum C (n-1) 0+4):=
    (Primrec.nat_add.to_comp.comp hbranch (Computable.const 4))
  exact (ifComp (boolEqComp Computable.id (Computable.const 0)) (Computable.const 2)
    (ifComp hlegal (ifComp (boolEqComp hdom (Computable.const 1)) plus4
      (ifComp (boolEqComp hdom (Computable.const 2)) (Computable.const 2) (Computable.const 1)))
      (Computable.const 1))).of_eq (fun n=>by by_cases h:n=0 <;>simp [collapseSeedNum,h])

noncomputable def collapseLimitNum {I:Index}(C:CoherentTags I)(e:Encoding I)
    (S:ImmediateSuccessors C)(n k:Nat):Nat:=
  if n=0 then topSequence I k else
    if numericGuard C (n-1) then uniformNormalizedCode C e S (n-1) k+1 else 0

theorem collapseLimitNumComp {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (U:UniformTags C)(R:RecursiveIndex I):Computable₂ (collapseLimitNum C e S):=by
  have hN:=predComp.comp (Computable.fst : Computable (fun p:Nat×Nat=>p.1))
  exact (ifComp (boolEqComp Computable.fst (Computable.const 0)) ((topSequenceComp I).comp Computable.snd)
    (ifComp ((numericGuardComp C U R).comp hN)
      (succComp.comp ((uniformNormalizedCodeComp C e S U R).comp hN Computable.snd))
      (Computable.const 0))).to₂.of_eq (fun p=>by rcases p with ⟨n,k⟩;by_cases h:n=0 <;>simp [h,collapseLimitNum])

theorem collapseSeedExact {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (G:GreatestTag I)(n:Nat):
    collapseSeedNum C n=seedDomain (collapseCoherent C e S G) n:=by
  cases n with
  | zero=>simp [collapseSeedNum,seedDomain,collapseCoherent,collapseKindTop]
  | succ n=>
    have hn:code (uncode n)+1=n+1:=collapseUncodeCode n
    rw [←hn]
    let a:=uncode n
    change collapseSeedNum C (code a+1)=_
    have hN:code a+1≠0:=Nat.succ_ne_zero _
    simp only [collapseSeedNum,hN,ite_false,Nat.add_sub_cancel,legalNumExact,domainNumExact]
    change _=(match collapseKind C e S (code a+1) with
      | .zero=>1 | .succ μ=>μ+3 | .limit _=>2)
    by_cases ha:rawLegal I a=true
    · simp only [ha,ite_true]
      cases h:domain C a with
      | empty=>rw [collapseKindEmpty C e S a ha h];rfl
      | successor=>
        rw [collapseKindSucc C e S a ha h]
        simp [h,domainCode,uniformBranchNumExact]
      | numeric=>rw [collapseKindNumeric C e S a ha h];simp [domainCode]
      | high μ=>
        have h1:μ+3≠1:=by omega
        have h2:μ+3≠2:=by omega
        rw [collapseKindHigh C e S a ha h]
        simp [domainCode,h,h1,h2]
    · have hz:collapseKind C e S (code a+1)=.zero:=by simp [collapseKind,uncode_code,ha]
      rw [hz]
      simp [ha]

theorem collapseLimitExact {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (G:GreatestTag I)(n k:Nat):
    collapseLimitNum C e S n k=limitValue (collapseCoherent C e S G) n k:=by
  cases n with
  | zero=>simp [collapseLimitNum,limitValue,collapseCoherent,collapseKindTop]
  | succ n=>
    have hn:code (uncode n)+1=n+1:=collapseUncodeCode n
    rw [←hn]
    let a:=uncode n
    change collapseLimitNum C e S (code a+1) k=_
    have hN:code a+1≠0:=Nat.succ_ne_zero _
    simp only [collapseLimitNum,hN,ite_false,Nat.add_sub_cancel]
    change _=(match collapseKind C e S (code a+1) with | .limit f=>f k | _=>0)
    by_cases ha:rawLegal I a=true
    · cases h:domain C a with
      | empty=>
        rw [collapseKindEmpty C e S a ha h]
        have hg:numericGuard C (code a)≠true:=fun q=>by
          have hv:=(guardExact C _).mp q;rw [uncode_code,h] at hv;cases hv.2
        simp [hg]
      | successor=>
        rw [collapseKindSucc C e S a ha h]
        have hg:numericGuard C (code a)≠true:=fun q=>by
          have hv:=(guardExact C _).mp q;rw [uncode_code,h] at hv;cases hv.2
        simp [hg]
      | high μ=>
        rw [collapseKindHigh C e S a ha h]
        have hg:numericGuard C (code a)≠true:=fun q=>by
          have hv:=(guardExact C _).mp q;rw [uncode_code,h] at hv;cases hv.2
        simp [hg]
      | numeric=>
        rw [collapseKindNumeric C e S a ha h]
        have hg:numericGuard C (code a)=true:=(guardExact C _).mpr (by simp [uncode_code,ha,h])
        simp [hg,uniformNormalizedCodeExact C e S a ha h]
    · have hz:collapseKind C e S (code a+1)=.zero:=by simp [collapseKind,uncode_code,ha]
      have hg:numericGuard C (code a)≠true:=fun q=>by
        have hv:=(guardExact C _).mp q;rw [uncode_code] at hv;exact ha hv.1
      rw [hz];simp [hg]

/-- Joint recursive closure of the actual returned coherent generalized
collapse index. Both the tag classifier and child functions are uniform
in the natural tag, not just individually computable. -/
theorem collapseUniformTags {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (G:GreatestTag I)(U:UniformTags C)(R:RecursiveIndex I):
    UniformTags (collapseCoherent C e S G) where
  seedComp:=(collapseSeedNumComp C U R).of_eq (collapseSeedExact C e S G)
  childrenComp:=(collapseLimitNumComp C e S U R).of_eq (fun p=>collapseLimitExact C e S G p.1 p.2)

#print axioms collapseUniformTags
end NativeLongAsk.OrderSemantic.OrbitPosition
