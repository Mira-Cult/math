import OrdinalAnalysisAdaptersOrbitPositions436.IterativeBranchComputable
import OrdinalAnalysisAdaptersOrbitPositions436.RawCompareNumeric
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code)

def pairAbove {I:Index}(C:CoherentTags I)(a:RawTerm)(p:Nat×Nat)(k:Nat):Bool:=
  rawBefore I (branch C a (.num p.1)) (branch C a (.num k))&&
  rawBefore I (branch C a (.num p.2)) (branch C a (.num k))

theorem pairAboveComp {I:Index}(C:CoherentTags I)(rc:RecursiveTagChildren C)
    (r:RecursiveIndex I)(a:RawTerm):Computable₂ (pairAbove C a):=by
  have h:Computable (fun n:Nat=>branchEncoded C a (0,n)):=
    (fixedBranchComputable C rc a).comp ((Computable.const 0).pair Computable.id)
  have hbefore:Computable₂ (rawBeforeNum I.before):=rawBeforeNumComp r.beforeComp
  have h1:Computable (fun p:(Nat×Nat)×Nat=>rawBeforeNum I.before (branchEncoded C a (0,p.1.1)) (branchEncoded C a (0,p.2))):=
    hbefore.comp (h.comp (Computable.fst.comp Computable.fst)) (h.comp Computable.snd)
  have h2:Computable (fun p:(Nat×Nat)×Nat=>rawBeforeNum I.before (branchEncoded C a (0,p.1.2)) (branchEncoded C a (0,p.2))):=
    hbefore.comp (h.comp (Computable.snd.comp Computable.fst)) (h.comp Computable.snd)
  exact (boolAndComp h1 h2).to₂.of_eq
    (fun p=>by simp [branchEncodedNum,rawBeforeNumExact,pairAbove])

theorem aboveExists {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (a:RawTerm)(ha:rawLegal I a=true)(hd:domain C a=.numeric)(p:Nat×Nat):
    ∃ k,pairAbove C a p k=true:=by
  obtain ⟨k,h1,h2⟩:=numericSuccessorCover C e S a ha hd p.1 p.2
  exact ⟨k,by simp [pairAbove,h1,h2]⟩

noncomputable def leastAbove {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (a:RawTerm)(ha:rawLegal I a=true)(hd:domain C a=.numeric)(p:Nat×Nat):Nat:=
  Nat.find (aboveExists C e S a ha hd p)

theorem leastAboveSpec {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (a:RawTerm)(ha:rawLegal I a=true)(hd:domain C a=.numeric)(p:Nat×Nat):
    pairAbove C a p (leastAbove C e S a ha hd p)=true:=
  Nat.find_spec (aboveExists C e S a ha hd p)

theorem leastAboveComp {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (r:RecursiveIndex I)(rc:RecursiveTagChildren C)(a:RawTerm)
    (ha:rawLegal I a=true)(hd:domain C a=.numeric):
    Computable (leastAbove C e S a ha hd):=by
  have h:Partrec (fun p => Nat.rfind (fun k=>Part.some (pairAbove C a p k))):=
    Partrec.rfind (pairAboveComp C rc r a).partrec
  apply h.of_eq
  intro p
  apply Part.eq_some_iff.mpr
  apply Nat.mem_rfind.mpr
  refine ⟨Part.mem_some_iff.mpr (leastAboveSpec C e S a ha hd p).symm,?_⟩
  intro m hm
  exact Part.mem_some_iff.mpr ((Bool.eq_false_iff.mpr (Nat.find_min (aboveExists C e S a ha hd p) hm))).symm

noncomputable def normalizedIndex {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (a:RawTerm)(ha:rawLegal I a=true)(hd:domain C a=.numeric)(n:Nat):Nat:=
  Nat.rec 0 (fun j k=>leastAbove C e S a ha hd (k,j+1)) n

noncomputable def normalizedBranch {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (a:RawTerm)(ha:rawLegal I a=true)(hd:domain C a=.numeric)(n:Nat):RawTerm:=
  branch C a (.num (normalizedIndex C e S a ha hd n))

theorem normalizedIndexComp {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (r:RecursiveIndex I)(rc:RecursiveTagChildren C)(a:RawTerm)
    (ha:rawLegal I a=true)(hd:domain C a=.numeric):
    Computable (normalizedIndex C e S a ha hd):=
  Computable.nat_rec Computable.id (Computable.const 0)
    (((leastAboveComp C e S r rc a ha hd).comp
      ((Computable.snd.comp Computable.snd).pair (succComp.comp (Computable.fst.comp Computable.snd)))).to₂)

theorem normalizedBranchComp {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (r:RecursiveIndex I)(rc:RecursiveTagChildren C)(a:RawTerm)
    (ha:rawLegal I a=true)(hd:domain C a=.numeric):
    Computable (fun n=>code (normalizedBranch C e S a ha hd n)):=
  ((fixedBranchComputable C rc a).comp ((Computable.const 0).pair (normalizedIndexComp C e S r rc a ha hd))).of_eq
    (fun n=>branchEncodedNum C a (normalizedIndex C e S a ha hd n))

theorem normalizedLegal {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (a:RawTerm)(ha:rawLegal I a=true)(hd:domain C a=.numeric)(n:Nat):
    rawLegal I (normalizedBranch C e S a ha hd n)=true:=
  legalBranch C e a ha (.num (normalizedIndex C e S a ha hd n)) (by rw [hd];trivial) trivial

theorem normalizedBelow {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (a:RawTerm)(ha:rawLegal I a=true)(hd:domain C a=.numeric)(n:Nat):
    rawBefore I (normalizedBranch C e S a ha hd n) a=true:=
  branchStrict C e a (rawLegalLabels _ ha) (.num (normalizedIndex C e S a ha hd n)) (by rw [hd];trivial)

theorem normalizedStep {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (a:RawTerm)(ha:rawLegal I a=true)(hd:domain C a=.numeric)(n:Nat):
    rawBefore I (normalizedBranch C e S a ha hd n) (normalizedBranch C e S a ha hd (n+1))=true:=by
  have h:=leastAboveSpec C e S a ha hd (normalizedIndex C e S a ha hd n,n+1)
  simp only [pairAbove,Bool.and_eq_true] at h
  exact h.1

theorem normalizedIncreasing {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (a:RawTerm)(ha:rawLegal I a=true)(hd:domain C a=.numeric){m n:Nat}(hm:m<n):
    rawBefore I (normalizedBranch C e S a ha hd m) (normalizedBranch C e S a ha hd n)=true:=by
  induction n generalizing m with
  | zero=>omega
  | succ n ih=>
    by_cases h:m=n
    · subst m;exact normalizedStep C e S a ha hd n
    · have hmn:m<n:=by omega
      exact rawTrans e (rawLegalLabels _ (normalizedLegal C e S a ha hd m))
        (rawLegalLabels _ (normalizedLegal C e S a ha hd n))
        (rawLegalLabels _ (normalizedLegal C e S a ha hd (n+1))) (ih hmn)
        (normalizedStep C e S a ha hd n)

theorem normalizedRawDominates {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (a:RawTerm)(ha:rawLegal I a=true)(hd:domain C a=.numeric)(n:Nat):
    RawLe I (branch C a (.num n)) (normalizedBranch C e S a ha hd n):=by
  cases n with
  | zero=>exact .inl rfl
  | succ n=>
    have h:=leastAboveSpec C e S a ha hd (normalizedIndex C e S a ha hd n,n+1)
    simp only [pairAbove,Bool.and_eq_true] at h
    exact .inr h.2

/-- Genuine recursively generated, increasing and strictly cofinal
fundamental sequence for the fixed legal numerical node. -/
theorem normalizedCover {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (a:RawTerm)(ha:rawLegal I a=true)(hd:domain C a=.numeric)
    (d:RawTerm)(hdL:rawLegal I d=true)(hda:rawBefore I d a=true):
    ∃ n,rawBefore I d (normalizedBranch C e S a ha hd n)=true:=by
  obtain ⟨n,hn⟩:=numericalCover C e S a (rawLegalLabels _ ha) hd d hdL hda
  exact ⟨n,rawLtLe e (rawLegalLabels _ hdL)
    (branchLabels C a (rawLegalLabels _ ha) (.num n) (by rw [hd];trivial))
    (rawLegalLabels _ (normalizedLegal C e S a ha hd n)) hn
    (normalizedRawDominates C e S a ha hd n)⟩

#print axioms leastAboveComp
#print axioms normalizedBranchComp
#print axioms normalizedIncreasing
#print axioms normalizedCover
end NativeLongAsk.OrderSemantic.OrbitPosition
