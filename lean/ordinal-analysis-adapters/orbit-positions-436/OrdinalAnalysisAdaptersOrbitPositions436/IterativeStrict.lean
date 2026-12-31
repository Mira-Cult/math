import OrdinalAnalysisAdaptersOrbitPositions436.IterativeMonotone
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
namespace NativeLongAsk.OrderSemantic.OrbitPosition

def OuterBound (I:Index)(μ:Nat):RawTerm→Prop
 | .zero=>True
 | .cons i _ t=>(i=μ∨I.before i μ=true)∧OuterBound I μ t

def BranchAdmits (I:Index):Domain→BranchInput→Prop
 | .empty,_=>False
 | .successor,.num n=>n=0
 | .numeric,.num _=>True
 | .high μ,.high z=>rawLabels I z∧OuterBound I μ z
 | _,_=>False

theorem tagTrans {I:Index}(e:Encoding I){i j k:Nat}
    (hi:I.valid i=true)(hj:I.valid j=true)(hk:I.valid k=true)
    (h:I.before i j=true)(q:I.before j k=true):I.before i k=true:=
  (e.exactOrder _ _ hi hk).mp
    (Key.LT.trans ((e.exactOrder _ _ hi hj).mpr h) ((e.exactOrder _ _ hj hk).mpr q))

theorem unitAdmitted {I:Index}(C:CoherentTags I){μ:Nat}(hm:I.valid μ=true):
    BranchAdmits I (.high μ) (.high (unit I)):=by
  exact ⟨⟨C.bottomValid,trivial,trivial⟩,(C.min μ hm).elim (fun h=>.inl h.symm) Or.inr,trivial⟩

theorem principalAdmitted {I:Index}{μ:Nat}{t:RawTerm}(hm:I.valid μ=true)
    (ht:rawLabels I t):BranchAdmits I (.high μ) (.high (principal μ t)):=by
  exact ⟨⟨hm,ht,trivial⟩,.inl rfl,trivial⟩

theorem repeatLabels {I:Index}(i:Nat)(a:RawTerm)(hi:I.valid i=true)(ha:rawLabels I a)(n:Nat):
    rawLabels I (repeatRaw i a n):=by
  induction n with
  | zero=>trivial
  | succ n ih=>exact ⟨hi,ha,ih⟩

/-- Admitted branches retain valid tags, including every freshly iterated
high argument. This is raw label validity, not the stronger generator
legality statement. -/
theorem branchLabels {I:Index}(C:CoherentTags I)(t:RawTerm)(ht:rawLabels I t)
    (z:BranchInput)(hz:BranchAdmits I (domain C t) z):
    rawLabels I (branch C t z):=by
  induction t generalizing z with
  | zero=>exact False.elim hz
  | cons i a t ia it=>
    cases t with
    | cons j b t=>
      rw [branch]
      exact ⟨ht.1,ht.2.1,it ht.2.2 z hz⟩
    | zero=>
      cases a with
      | zero=>
        rw [branch]
        cases e:C.kind i with
        | zero=>trivial
        | succ μ=>
          rw [domain,e] at hz
          cases z with
          | num n=>exact False.elim hz
          | high r=>exact hz.1
        | limit f=>
          exact ⟨(C.limitValid _ _ ht.1 e _).1,trivial,trivial⟩
      | cons j b t=>
        rw [branch]
        rw [domain] at hz
        cases e:domain C (.cons j b t) with
        | empty=>simp [e,Domain.collapse,BranchAdmits] at hz
        | successor=>
          apply repeatLabels i _ ht.1
          apply ia ht.2.1 (.num 0)
          rw [e];rfl
        | numeric=>
          refine ⟨ht.1,ia ht.2.1 z ?_,trivial⟩
          simpa [e,Domain.collapse] using hz
        | high μ=>
          by_cases hb:I.before μ i=true
          · simp only [hb,ite_true]
            refine ⟨ht.1,ia ht.2.1 z ?_,trivial⟩
            simpa [e,Domain.collapse,hb] using hz
          · have hf:I.before μ i=false:=Bool.eq_false_iff.mpr hb
            simp only [hf,ite_false,Bool.false_eq_true] 
            have hm:=highTagValid C (.cons j b t) ht.2.1 e
            have loop (n:Nat):BranchAdmits I (.high μ) (.high (highSequence C (.cons j b t) μ n)):=by
              induction n with
              | zero=>exact unitAdmitted C hm
              | succ n ih=>
                apply principalAdmitted hm
                apply ia ht.2.1
                rwa [e]
            refine ⟨ht.1,ia ht.2.1 _ ?_,trivial⟩
            rw [e]
            exact loop z.numValue

theorem boundedBelow {I:Index}(e:Encoding I){i μ:Nat}{z:RawTerm}
    (hi:I.valid i=true)(hm:I.valid μ=true)(hz:rawLabels I z)
    (h:OuterBound I μ z)(hmi:I.before μ i=true):
    rawBefore I z (principal i .zero)=true:=by
  cases z with
  | zero=>simp [principal,rawBefore]
  | cons j a t=>
    have q:I.before j i=true:=by
      rcases h.1 with rfl|q
      · exact hmi
      · exact tagTrans e hz.1 hm hi q hmi
    simp [principal,rawBefore,q]

theorem repeatBelow {I:Index}{i:Nat}{a b:RawTerm}
    (h:rawBefore I a b=true)(n:Nat):
    rawBefore I (repeatRaw i a n) (principal i b)=true:=by
  cases n <;> simp [repeatRaw,principal,rawBefore,h]

/-- Every admitted high, successor and numerical branch is a strict raw
syntactic predecessor for arbitrary coherently indexed finite terms.
No global well-foundedness premise or proof search enters the proof. -/
theorem branchStrict {I:Index}(C:CoherentTags I)(e:Encoding I)
    (t:RawTerm)(ht:rawLabels I t)(z:BranchInput)
    (hz:BranchAdmits I (domain C t) z):
    rawBefore I (branch C t z) t=true:=by
  induction t generalizing z with
  | zero=>exact False.elim hz
  | cons i a t ia it=>
    cases t with
    | cons j b t=>
      rw [branch]
      exact rawPrefix I i a (it ht.2.2 z hz)
    | zero=>
      cases a with
      | zero=>
        rw [branch]
        cases h:C.kind i with
        | zero=>simp [rawBefore]
        | succ μ=>
          rw [domain,h] at hz
          cases z with
          | num n=>exact False.elim hz
          | high z=>
            have hh:=C.succValid i μ ht.1 h
            exact boundedBelow e ht.1 hh.1 hz.1 hz.2 hh.2
        | limit f=>
          have hh:=C.limitValid i f ht.1 h z.numValue
          simp [principal,rawBefore,hh.2]
      | cons j b t=>
        rw [branch]
        rw [domain] at hz
        cases h:domain C (.cons j b t) with
        | empty=>simp [h,Domain.collapse,BranchAdmits] at hz
        | successor=>
          apply repeatBelow
          apply ia ht.2.1
          rw [h];rfl
        | numeric=>
          apply rawPrincipal
          apply ia ht.2.1
          simpa [h,Domain.collapse] using hz
        | high μ=>
          by_cases hb:I.before μ i=true
          · simp only [hb,ite_true]
            apply rawPrincipal
            apply ia ht.2.1
            simpa [h,Domain.collapse,hb] using hz
          · have hf:I.before μ i=false:=Bool.eq_false_iff.mpr hb
            simp only [hf,ite_false,Bool.false_eq_true]
            have hm:=highTagValid C (.cons j b t) ht.2.1 h
            have loop (n:Nat):BranchAdmits I (.high μ) (.high (highSequence C (.cons j b t) μ n)):=by
              induction n with
              | zero=>exact unitAdmitted C hm
              | succ n ih=>
                apply principalAdmitted hm
                apply branchLabels C _ ht.2.1
                rwa [h]
            apply rawPrincipal
            apply ia ht.2.1
            rw [h]
            exact loop z.numValue

#print axioms branchLabels
#print axioms branchStrict
end NativeLongAsk.OrderSemantic.OrbitPosition
