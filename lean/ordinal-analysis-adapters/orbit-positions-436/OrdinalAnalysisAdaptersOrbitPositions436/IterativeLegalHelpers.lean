import OrdinalAnalysisAdaptersOrbitPositions436.GeneratorBranch
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
namespace NativeLongAsk.OrderSemantic.OrbitPosition

theorem legalParts {I:Index}{i:Nat}{a t:RawTerm}(h:rawLegal I (.cons i a t)=true):
    I.valid i=true∧rawLegal I a=true∧rawLegal I t=true∧
      generatorsBelow I i a∧headOK I i a t=true:=by
  simp only [rawLegal,Bool.and_eq_true,List.all_eq_true] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩
theorem legalMake {I:Index}{i:Nat}{a t:RawTerm}
    (hi:I.valid i=true)(ha:rawLegal I a=true)(ht:rawLegal I t=true)
    (hg:generatorsBelow I i a)(hh:headOK I i a t=true):
    rawLegal I (.cons i a t)=true:=by
  simp only [rawLegal,Bool.and_eq_true,List.all_eq_true]
  exact ⟨⟨⟨⟨hi,ha⟩,ht⟩,hg⟩,hh⟩
theorem legalPrincipal {I:Index}{i:Nat}{a:RawTerm}(hi:I.valid i=true)
    (ha:rawLegal I a=true)(hg:generatorsBelow I i a):rawLegal I (principal i a)=true:=
  legalMake hi ha rfl hg rfl
theorem legalZeroPrincipal {I:Index}{i:Nat}(hi:I.valid i=true):
    rawLegal I (principal i .zero)=true:=
  legalPrincipal hi rfl (by intro x h;cases h)
theorem legalRepeat {I:Index}(e:Encoding I){i:Nat}{a:RawTerm}(hi:I.valid i=true)
    (ha:rawLegal I a=true)(hg:generatorsBelow I i a)(n:Nat):rawLegal I (repeatRaw i a n)=true:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    apply legalMake hi ha ih hg
    cases n with
    | zero=>rfl
    | succ n=>
      have hn:rawBefore I a a=false:=Bool.eq_false_iff.mpr (rawIrrefl e (rawLegalLabels _ ha))
      simp [repeatRaw,headOK,hn]

theorem tagTri {I:Index}(e:Encoding I){i j:Nat}(hi:I.valid i=true)(hj:I.valid j=true):
    I.before i j=true∨i=j∨I.before j i=true:=by
  rcases Key.trichotomy (e.encode i) (e.encode j) with h|h|h
  · exact .inl ((e.exactOrder _ _ hi hj).mp h)
  · exact .inr (.inl (e.inj hi hj h))
  · exact .inr (.inr ((e.exactOrder _ _ hj hi).mp h))

/-- Raising the generator threshold only removes generators. -/
theorem generatorThreshold {I:Index}(e:Encoding I){i μ:Nat}
    (hi:I.valid i=true)(hm:I.valid μ=true)(h:i=μ∨I.before i μ=true)
    (t:RawTerm)(ht:rawLabels I t){x:RawTerm}
    (hx:x∈generators I μ t):x∈generators I i t:=by
  induction t with
  | zero=>simp [generators] at hx
  | cons j a b ia ib=>
    rw [generators] at hx ⊢
    rcases List.mem_append.mp hx with hx|hx
    · by_cases q:I.before j μ=true
      · simp [q] at hx
      · have hj:I.before j i≠true:=by
          intro ht'
          rcases h with rfl|h
          · exact q ht'
          · exact q (tagTrans e ht.1 hi hm ht' h)
        simp only [q,Bool.false_eq_true,ite_false] at hx
        apply List.mem_append_left
        simp only [hj,Bool.false_eq_true,ite_false]
        rcases List.mem_cons.mp hx with rfl|hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ia ht.2.1 hx)
    · exact List.mem_append_right _ (ib ht.2.2 hx)

theorem generatorsBoundEmpty {I:Index}(e:Encoding I){i μ:Nat}
    (hi:I.valid i=true)(hm:I.valid μ=true)(h:I.before μ i=true)
    (z:RawTerm)(hz:rawLabels I z)(hb:OuterBound I μ z):generators I i z=[]:=by
  induction z with
  | zero=>rfl
  | cons j a z ia iz=>
    have hj:I.before j i=true:=by
      rcases hb.1 with rfl|q
      · exact h
      · exact tagTrans e hz.1 hm hi q h
    simp [generators,hj,iz hz.2.2 hb.2]

theorem numeralGens {I:Index}(u n:Nat){x:RawTerm}
    (hx:x∈generators I u (inputTerm I (.num n))):x=.zero:=
  principalZeroGen I.bottom u (repeatGenerators u I.bottom .zero n hx)

theorem numericNonzero {I:Index}(C:CoherentTags I)(t:RawTerm)
    (h:domain C t=.numeric)(n:Nat):branch C t (.num n)≠.zero:=by
  cases t with
  | zero=>cases h
  | cons i a t=>
    cases t with
    | cons j b t=>rw [branch];intro q;cases q
    | zero=>
      cases a with
      | zero=>
        rw [domain] at h
        rw [branch]
        cases e:C.kind i <;>simp [e,principal] at h ⊢
      | cons j b t=>
        rw [domain] at h
        rw [branch]
        cases e:domain C (.cons j b t) with
        | empty=>simp [e,Domain.collapse] at h
        | successor=>simp [repeatRaw,BranchInput.numValue]
        | numeric=>simp [principal]
        | high μ=>
          by_cases hb:I.before μ i=true
          · simp [Domain.collapse,e,hb] at h
          · simp [hb,principal]

theorem highSequenceNonzero {I:Index}(C:CoherentTags I)(t:RawTerm)(μ n:Nat):
    highSequence C t μ n≠.zero:=by
  cases n <;>intro h <;>cases h

/-- A smaller tail cannot violate the head's existing nonincreasing
principal condition. -/
theorem headPreserve {I:Index}(e:Encoding I){i:Nat}{a b c:RawTerm}
    (hi:I.valid i=true)(ha:rawLabels I a)(hb:rawLabels I b)(hc:rawLabels I c)
    (h:headOK I i a b=true)(hbc:rawBefore I c b=true):
    headOK I i a c=true:=by
  cases c with
  | zero=>rfl
  | cons k x s=>
    cases b with
    | zero=>simp [rawBefore] at hbc
    | cons j y t=>
      have hh:=rawHeadLe (.inr hbc)
      simp only [headOK,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true] at h ⊢
      rcases h with h|⟨rfl,h⟩
      · rcases hh with hh|⟨rfl,_⟩
        · exact .inl (tagTrans e hc.1 hb.1 hi hh h)
        · exact .inl h
      · rcases hh with hh|⟨rfl,hxy⟩
        · exact .inl hh
        · refine .inr ⟨rfl,?_⟩
          by_cases hax:rawBefore I a x=true
          · have q:=rawLtLe e ha hc.2.1 hb.2.1 hax hxy
            simp [q] at h
          · simp [hax]

#print axioms legalRepeat
#print axioms generatorThreshold
#print axioms headPreserve
end NativeLongAsk.OrderSemantic.OrbitPosition
