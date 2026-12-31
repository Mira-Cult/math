import OrdinalAnalysisAdaptersOrbitPositions436.UniformBranchExact
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code uncode code_uncode uncode_code)

def numericGuard {I:Index}(C:CoherentTags I)(n:Nat):Bool:=
  legalNum I.valid I.before n&&decide (domainNum C n=2)

theorem guardExact {I:Index}(C:CoherentTags I)(n:Nat):
    numericGuard C n=true↔rawLegal I (uncode n)=true∧domain C (uncode n)=.numeric:=by
  have h:=legalNumExact I (uncode n)
  rw [code_uncode] at h
  simp only [numericGuard,h,Bool.and_eq_true,decide_eq_true_eq,domainNumAll]
  cases domain C (uncode n) <;>simp [domainCode]

theorem numericGuardComp {I:Index}(C:CoherentTags I)(U:UniformTags C)(R:RecursiveIndex I):
    Computable (numericGuard C):=
  boolAndComp (legalNumComp R.validComp R.beforeComp)
    (boolEqComp (domainNumComp C U R) (Computable.const 2))

def uniformBranchNum {I:Index}(C:CoherentTags I)(a n:Nat):Nat:=
  branchEncoded C (uncode a) (0,n)
theorem uniformBranchNumComp {I:Index}(C:CoherentTags I)(U:UniformTags C)(R:RecursiveIndex I):
    Computable₂ (uniformBranchNum C):=
  ((branchUniformComp C U R).comp (Computable.fst.pair ((Computable.const 0).pair Computable.snd))).to₂
theorem uniformBranchNumExact {I:Index}(C:CoherentTags I)(a:RawTerm)(n:Nat):
    uniformBranchNum C (code a) n=code (branch C a (.num n)):=by
  simp [uniformBranchNum,uncode_code,branchEncodedNum]

/-- Totalized test for a joint raw-expression/branch-pair selector.
Malformed and nonnumerical indices use a harmless trivial guard. -/
def uniformAbove {I:Index}(C:CoherentTags I)(p:Nat×Nat×Nat)(k:Nat):Bool:=
  if numericGuard C p.1 then
    rawBeforeNum I.before (uniformBranchNum C p.1 p.2.1) (uniformBranchNum C p.1 k)&&
    rawBeforeNum I.before (uniformBranchNum C p.1 p.2.2) (uniformBranchNum C p.1 k)
  else true

theorem uniformAboveComp {I:Index}(C:CoherentTags I)(U:UniformTags C)(R:RecursiveIndex I):
    Computable₂ (uniformAbove C):=by
  let X:=(Nat×Nat×Nat)×Nat
  have ha:Computable (fun p:X=>p.1.1):=Computable.fst.comp Computable.fst
  have hm:Computable (fun p:X=>p.1.2.1):=Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hn:Computable (fun p:X=>p.1.2.2):=Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hb:=uniformBranchNumComp C U R
  have hk:=hb.comp ha Computable.snd
  have hbefore:=rawBeforeNumComp R.beforeComp
  exact (ifComp ((numericGuardComp C U R).comp ha)
    (boolAndComp (hbefore.comp (hb.comp ha hm) hk) (hbefore.comp (hb.comp ha hn) hk))
    (Computable.const true)).to₂

theorem uniformAboveExact {I:Index}(C:CoherentTags I)(a:RawTerm)
    (ha:rawLegal I a=true)(h:domain C a=.numeric)(m n k:Nat):
    uniformAbove C (code a,m,n) k=pairAbove C a (m,n) k:=by
  have hg:numericGuard C (code a)=true:=(guardExact C _).mpr (by simp [uncode_code,ha,h])
  simp [uniformAbove,hg,uniformBranchNumExact,rawBeforeNumExact,pairAbove]

theorem uniformAboveExists {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (p:Nat×Nat×Nat):∃ k,uniformAbove C p k=true:=by
  rcases p with ⟨a,m,n⟩
  by_cases h:numericGuard C a=true
  · have ha:rawLegal I (uncode a)=true∧domain C (uncode a)=.numeric:=(guardExact C a).mp h
    obtain ⟨k,hk⟩:=aboveExists C e S (uncode a) ha.1 ha.2 (m,n)
    have eq:=uniformAboveExact C (uncode a) ha.1 ha.2 m n k
    rw [code_uncode] at eq
    exact ⟨k,eq.trans hk⟩
  · exact ⟨0,by simp [uniformAbove,h]⟩

noncomputable def uniformLeast {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (p:Nat×Nat×Nat):Nat:=Nat.find (uniformAboveExists C e S p)

theorem uniformLeastComp {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (U:UniformTags C)(R:RecursiveIndex I):Computable (uniformLeast C e S):=by
  have h:Partrec (fun p=>Nat.rfind (fun k=>Part.some (uniformAbove C p k))):=
    Partrec.rfind (uniformAboveComp C U R).partrec
  apply h.of_eq
  intro p
  apply Part.eq_some_iff.mpr
  apply Nat.mem_rfind.mpr
  refine ⟨Part.mem_some_iff.mpr (Nat.find_spec (uniformAboveExists C e S p)).symm,?_⟩
  intro m hm
  exact Part.mem_some_iff.mpr ((Bool.eq_false_iff.mpr (Nat.find_min (uniformAboveExists C e S p) hm))).symm

theorem uniformLeastExact {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (a:RawTerm)(ha:rawLegal I a=true)(h:domain C a=.numeric)(m n:Nat):
    uniformLeast C e S (code a,m,n)=leastAbove C e S a ha h (m,n):=
  Nat.find_congr' (fun {k}=>by rw [uniformAboveExact C a ha h m n k])

noncomputable def uniformNormalizedIndex {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (a n:Nat):Nat:=Nat.rec 0 (fun j k=>uniformLeast C e S (a,k,j+1)) n

theorem uniformNormalizedIndexComp {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (U:UniformTags C)(R:RecursiveIndex I):Computable₂ (uniformNormalizedIndex C e S):=
  (Computable.nat_rec Computable.snd (Computable.const 0)
    (((uniformLeastComp C e S U R).comp
      ((Computable.fst.comp Computable.fst).pair
        ((Computable.snd.comp Computable.snd).pair
          (succComp.comp (Computable.fst.comp Computable.snd))))).to₂)).to₂

theorem uniformNormalizedIndexExact {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (a:RawTerm)(ha:rawLegal I a=true)(h:domain C a=.numeric)(n:Nat):
    uniformNormalizedIndex C e S (code a) n=normalizedIndex C e S a ha h n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change uniformLeast C e S (code a,uniformNormalizedIndex C e S (code a) n,n+1)=
      leastAbove C e S a ha h (normalizedIndex C e S a ha h n,n+1)
    rw [ih,uniformLeastExact]

noncomputable def uniformNormalizedCode {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (a n:Nat):Nat:=uniformBranchNum C a (uniformNormalizedIndex C e S a n)
theorem uniformNormalizedCodeComp {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (U:UniformTags C)(R:RecursiveIndex I):Computable₂ (uniformNormalizedCode C e S):=
  ((uniformBranchNumComp C U R).comp Computable.fst (uniformNormalizedIndexComp C e S U R)).to₂

theorem uniformNormalizedCodeExact {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (a:RawTerm)(ha:rawLegal I a=true)(h:domain C a=.numeric)(n:Nat):
    uniformNormalizedCode C e S (code a) n=code (normalizedBranch C e S a ha h n):=by
  rw [uniformNormalizedCode,uniformNormalizedIndexExact C e S a ha h n,uniformBranchNumExact]
  rfl

#print axioms uniformNormalizedCodeComp
#print axioms uniformNormalizedCodeExact
end NativeLongAsk.OrderSemantic.OrbitPosition
