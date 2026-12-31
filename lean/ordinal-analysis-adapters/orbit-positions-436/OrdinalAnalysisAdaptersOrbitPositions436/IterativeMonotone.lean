import OrdinalAnalysisAdaptersOrbitPositions436.IterativeRules
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
namespace NativeLongAsk.OrderSemantic.OrbitPosition
theorem rawPrefix (I:Index)(i:Nat)(a:RawTerm){s t:RawTerm}
    (h:rawBefore I s t=true):rawBefore I (.cons i a s) (.cons i a t)=true:=by
  simp [rawBefore,h]
theorem rawPrincipal (I:Index)(i:Nat){a b:RawTerm}
    (h:rawBefore I a b=true):rawBefore I (principal i a) (principal i b)=true:=by
  simp [principal,rawBefore,h]

/-- The high callback is strictly increasing in its whole supplied raw
argument, not just on single-principal inputs. -/
theorem highMonotone {I:Index}(C:CoherentTags I)(t:RawTerm)
    {μ:Nat}(hd:domain C t=.high μ){z w:RawTerm}
    (h:rawBefore I z w=true):rawBefore I (branch C t (.high z)) (branch C t (.high w))=true:=by
  induction t generalizing μ with
  | zero=>cases hd
  | cons i a t ia it=>
    cases t with
    | cons j b t=>
      rw [branch,branch]
      exact rawPrefix I i a (it hd)
    | zero=>
      cases a with
      | zero=>
        rw [domain] at hd
        rw [branch,branch]
        cases e:C.kind i <;> simp [e,BranchInput.highValue] at hd ⊢
        exact h
      | cons j b t=>
        rw [domain] at hd
        rw [branch,branch]
        cases e:domain C (.cons j b t) with
        | empty=>simp [e,Domain.collapse] at hd
        | successor=>simp [e,Domain.collapse] at hd
        | numeric=>simp [e,Domain.collapse] at hd
        | high ν=>
          by_cases hb:I.before ν i=true
          · simp only [e,Domain.collapse,hb,ite_true,Domain.high.injEq] at hd
            simp only [hb,ite_true]
            exact rawPrincipal I i (ia e)
          · have hf:I.before ν i=false:=Bool.eq_false_iff.mpr hb
            simp [e,Domain.collapse,hf] at hd

theorem highNonzero {I:Index}(C:CoherentTags I)(t:RawTerm)
    {μ:Nat}(hd:domain C t=.high μ){z:RawTerm}(hz:z≠.zero):
    branch C t (.high z)≠.zero:=by
  cases t with
  | zero=>cases hd
  | cons i a t=>
    cases t with
    | cons j b t=>rw [branch];intro e;cases e
    | zero=>
      cases a with
      | zero=>
        rw [domain] at hd
        rw [branch]
        cases e:C.kind i <;> simp [e,BranchInput.highValue] at hd ⊢
        exact hz
      | cons j b t=>
        rw [domain] at hd
        rw [branch]
        cases e:domain C (.cons j b t) with
        | empty=>simp [e,Domain.collapse] at hd
        | successor=>simp [e,Domain.collapse] at hd
        | numeric=>simp [e,Domain.collapse] at hd
        | high ν=>
          by_cases hb:I.before ν i=true
          · simp [hb,principal]
          · have hf:I.before ν i=false:=Bool.eq_false_iff.mpr hb
            simp [e,Domain.collapse,hf] at hd

theorem highTagValid {I:Index}(C:CoherentTags I)(t:RawTerm)
    (ht:rawLabels I t){μ:Nat}(hd:domain C t=.high μ):I.valid μ=true:=by
  induction t generalizing μ with
  | zero=>cases hd
  | cons i a t ia it=>
    cases t with
    | cons j b t=>exact it ht.2.2 hd
    | zero=>
      cases a with
      | zero=>
        rw [domain] at hd
        cases e:C.kind i with
        | zero=>simp [e] at hd
        | limit f=>simp [e] at hd
        | succ j=>
          simp only [e,Domain.high.injEq] at hd
          subst j
          exact (C.succValid i μ ht.1 e).1
      | cons j b t=>
        rw [domain] at hd
        cases e:domain C (.cons j b t) with
        | empty=>simp [e,Domain.collapse] at hd
        | successor=>simp [e,Domain.collapse] at hd
        | numeric=>simp [e,Domain.collapse] at hd
        | high ν=>
          by_cases hb:I.before ν i=true
          · simp only [e,Domain.collapse,hb,ite_true,Domain.high.injEq] at hd
            subst ν
            exact ia ht.2.1 e
          · have hf:I.before ν i=false:=Bool.eq_false_iff.mpr hb
            simp [e,Domain.collapse,hf] at hd

def highSequence {I:Index}(C:CoherentTags I)(a:RawTerm)(μ:Nat)(n:Nat):RawTerm:=
  Nat.rec (unit I) (fun _ x=>principal μ (branch C a (.high x))) n

theorem highSequenceStrict {I:Index}(C:CoherentTags I)(a:RawTerm)(μ:Nat)
    (ha:rawLabels I a)(hd:domain C a=.high μ)(n:Nat):
    rawBefore I (highSequence C a μ n) (highSequence C a μ (n+1))=true:=by
  induction n with
  | zero=>
    change rawBefore I (unit I) (principal μ (branch C a (.high (unit I))))=true
    rcases C.min μ (highTagValid C a ha hd) with e|h
    · subst μ
      apply rawPrincipal
      have h:=highNonzero C a hd (show unit I≠.zero by intro q;cases q)
      cases q:branch C a (.high (unit I)) with
      | zero=>exact False.elim (h q)
      | cons i b t=>simp [rawBefore]
    · simp [unit,principal,rawBefore,h]
  | succ n ih=>exact rawPrincipal I μ (highMonotone C a hd ih)

#print axioms highMonotone
#print axioms highSequenceStrict
end NativeLongAsk.OrderSemantic.OrbitPosition
