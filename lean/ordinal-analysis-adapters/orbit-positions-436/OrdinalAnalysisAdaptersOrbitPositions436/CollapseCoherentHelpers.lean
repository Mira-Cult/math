import OrdinalAnalysisAdaptersOrbitPositions436.IterativeNormalization
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code uncode code_uncode uncode_code)

theorem nonzeroDomain {I:Index}(C:CoherentTags I)(t:RawTerm)(h:t≠.zero):
    domain C t≠.empty:=by
  induction t with
  | zero=>contradiction
  | cons i a t ia it=>
    cases t with
    | cons j b t=>exact it (by intro q;cases q)
    | zero=>
      cases a with
      | zero=>rw [domain];cases C.kind i <;>simp
      | cons j b t=>
        have hn:=ia (by intro q;cases q)
        rw [domain]
        cases hd:domain C (.cons j b t) with
        | empty=>exact False.elim (hn hd)
        | successor|numeric=>simp [Domain.collapse]
        | high μ=>simp [Domain.collapse];split <;>simp

theorem highDomainBound {I:Index}(C:CoherentTags I)(e:Encoding I)
    (t:RawTerm)(ht:rawLabels I t){v μ:Nat}(hv:I.valid v=true)
    (hb:OuterBound I v t)(hd:domain C t=.high μ):
    I.before μ v=true:=by
  induction t generalizing v μ with
  | zero=>cases hd
  | cons i a t ia it=>
    cases t with
    | cons j b t=>exact it ht.2.2 hv hb.2 hd
    | zero=>
      cases a with
      | zero=>
        rw [domain] at hd
        cases h:C.kind i with
        | zero=>simp [h] at hd
        | limit f=>simp [h] at hd
        | succ ν=>
          simp only [h,Domain.high.injEq] at hd
          subst ν
          have hm:=C.succValid i μ ht.1 h
          exact tagLtLe e hm.1 ht.1 hv hm.2 hb.1
      | cons j b t=>
        rw [domain] at hd
        cases h:domain C (.cons j b t) with
        | empty=>simp [h,Domain.collapse] at hd
        | successor=>simp [h,Domain.collapse] at hd
        | numeric=>simp [h,Domain.collapse] at hd
        | high ν=>
          by_cases he:I.before ν i=true
          · simp only [h,Domain.collapse,he,ite_true,Domain.high.injEq] at hd
            subst ν
            exact tagLtLe e (highTagValid C _ ht.2.1 h) ht.1 hv he hb.1
          · simp [h,Domain.collapse,he] at hd

theorem properCountableDomain {I:Index}(C:CoherentTags I)(e:Encoding I)
    (a:RawTerm)(ha:rawLegal I a=true)(hc:countable I a=true)(hn:a≠.zero):
    domain C a=.successor∨domain C a=.numeric:=by
  cases h:domain C a with
  | empty=>exact False.elim (nonzeroDomain C a hn h)
  | successor=>exact .inl rfl
  | numeric=>exact .inr rfl
  | high μ=>
    have hm:=highTagValid C a (rawLegalLabels _ ha) h
    have hb:OuterBound I I.bottom a:=by
      cases a with
      | zero=>trivial
      | cons i b t=>
        have hi:i=I.bottom:=by simpa [countable] using hc
        subst i
        exact leadingBound e ha
    have hlt:=highDomainBound C e a (rawLegalLabels _ ha) C.bottomValid hb h
    rcases C.min μ hm with h|q
    · subst μ;exact False.elim (tagIrrefl e C.bottomValid hlt)
    · exact False.elim (tagAsymm e C.bottomValid hm q hlt)

theorem countableNumericalBranch {I:Index}(C:CoherentTags I)(a:RawTerm)
    (hc:countable I a=true)(n:Nat):
    countable I (branch C a (.num n))=true:=by
  cases a with
  | zero=>rw [branch];rfl
  | cons i a t=>
    have hi:i=I.bottom:=by simpa [countable] using hc
    subst i
    cases t with
    | cons j b t=>rw [branch];simp [countable]
    | zero=>
      cases a with
      | zero=>rw [branch,C.bottomZero];rfl
      | cons j b t=>
        rw [branch]
        cases h:domain C (.cons j b t) with
        | empty=>rfl
        | successor=>simp [repeatRaw,BranchInput.numValue,countable]
        | numeric=>simp [principal,countable]
        | high μ=>by_cases q:I.before μ I.bottom=true <;>simp [h,q,principal,countable,BranchInput.numValue,repeatRaw]

theorem collapseCodeValid {I:Index}(a:RawTerm)(ha:rawLegal I a=true)(hc:countable I a=true):
    (collapseIndex I).valid (code a+1)=true:=by
  simp [collapseIndex,uncode_code,ha,hc]
theorem collapseCodeBefore {I:Index}(a b:RawTerm):
    (collapseIndex I).before (code a+1) (code b+1)=rawBefore I a b:=by
  simp [collapseIndex,uncode_code]

theorem collapseUncodeCode (n:Nat):code (uncode n)+1=n+1:=by rw [code_uncode]

theorem collapseBranchValid {I:Index}(C:CoherentTags I)(e:Encoding I)(a:RawTerm)
    (ha:rawLegal I a=true)(hc:countable I a=true){n:Nat}
    (h:BranchAdmits I (domain C a) (.num n)):
    (collapseIndex I).valid (code (branch C a (.num n))+1)=true:=
  collapseCodeValid _ (legalBranch C e a ha _ h trivial) (countableNumericalBranch C a hc n)

#print axioms properCountableDomain
#print axioms collapseBranchValid
end NativeLongAsk.OrderSemantic.OrbitPosition
