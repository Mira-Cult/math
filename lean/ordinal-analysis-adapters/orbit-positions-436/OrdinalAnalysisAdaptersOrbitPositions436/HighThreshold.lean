import OrdinalAnalysisAdaptersOrbitPositions436.HighThresholdHelpers
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
namespace NativeLongAsk.OrderSemantic.OrbitPosition

def GenSubsetZero (I:Index)(μ:Nat)(z d:RawTerm):Prop:=
  ∀ u,I.valid u=true→TagLe I u μ→∀ y∈generators I u z,
    y∈generators I u d∨y=.zero

theorem zeroSubset {I:Index}(μ:Nat)(d:RawTerm):GenSubsetZero I μ .zero d:=by
  intro u hu h y hy;cases hy

/-- The high-domain threshold lemma. The target must be legal, which is
essential for the bounded-outer-class successor at the identity base.
Only the declared immediate-predecessor law of the decorated tag is used. -/
theorem highThreshold {I:Index}(C:CoherentTags I)(e:Encoding I)(S:ImmediateSuccessors C)
    (t:RawTerm)(ht:rawLabels I t){μ:Nat}(hd:domain C t=.high μ)
    (d:RawTerm)(hlegal:rawLegal I d=true)(hlt:rawBefore I d t=true):
    ∃ z,rawLegal I z=true∧OuterBound I μ z∧
      rawBefore I d (branch C t (.high z))=true∧GenSubsetZero I μ z d:=by
  induction t generalizing μ d with
  | zero=>cases hd
  | cons i a t ia it=>
    cases t with
    | cons j b t=>
      have htL:=ht
      have htail:=ht.2.2
      have hdom:domain C (.cons j b t)=.high μ:=hd
      cases d with
      | zero=>
        exact ⟨.zero,rfl,trivial,by rw [branch];simp [rawBefore],zeroSubset μ _⟩
      | cons k x s=>
        rcases rawConsLeParts (.inr hlt) with h|⟨he,q⟩
        · exact ⟨.zero,rfl,trivial,by rw [branch];simp [rawBefore,h],zeroSubset μ _⟩
        · subst k
          rcases q with q|⟨he,hs⟩
          · exact ⟨.zero,rfl,trivial,by rw [branch];simp [rawBefore,q],zeroSubset μ _⟩
          · subst x
            have hs':rawBefore I s (.cons j b t)=true:=by
              rcases hs with he|hs
              · subst s
                exact False.elim (rawIrrefl e htL hlt)
              · exact hs
            obtain ⟨z,hz,hzb,hzlt,hzg⟩:=it htail hdom s (legalParts hlegal).2.2.1 hs'
            refine ⟨z,hz,hzb,?_,?_⟩
            · rw [branch]
              exact rawPrefix I i a hzlt
            · intro u hu h y hy
              rcases hzg u hu h y hy with hy|hy
              · exact .inl (List.mem_append_right _ hy)
              · exact .inr hy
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
          have hm: I.valid μ=true:=(C.succValid i μ ht.1 h).1
          have hdb:OuterBound I μ d:=by
            cases d with
            | zero=>trivial
            | cons j a t=>
              have hj: I.valid j=true:=(legalParts hlegal).1
              have hjlt:=belowZeroPrincipal e ht.1 hlt
              have hjb:=S.cover i μ ht.1 h j hj hjlt
              exact outerWiden e hj hm hjb _ (rawLegalLabels _ hlegal) (leadingBound e hlegal)
          refine ⟨appendUnit I d,appendUnitLegal C e d hlegal,appendUnitBound C hm d hdb,?_,?_⟩
          · rw [branch,h]
            exact appendUnitStrict I d
          · intro u hu h y hy
            exact appendUnitGens u d hy
      | cons j b t=>
        rw [domain] at hd
        cases h:domain C (.cons j b t) with
        | empty=>simp [h,Domain.collapse] at hd
        | successor=>simp [h,Domain.collapse] at hd
        | numeric=>simp [h,Domain.collapse] at hd
        | high ν=>
          by_cases hb:I.before ν i=true
          · simp only [h,Domain.collapse,hb,ite_true,Domain.high.injEq] at hd
            subst ν
            have hm:=highTagValid C _ ht.2.1 h
            cases d with
            | zero=>
              exact ⟨.zero,rfl,trivial,by rw [branch];simp [h,hb,principal,rawBefore],zeroSubset μ _⟩
            | cons k x s=>
              rcases belowPrincipalParts e ht.1 ht.2.1 hlt with hp|⟨he,hx⟩
              · exact ⟨.zero,rfl,trivial,by rw [branch];simp [h,hb,principal,rawBefore,hp],zeroSubset μ _⟩
              · subst k
                have hxLegal:rawLegal I x=true:=(legalParts hlegal).2.1
                obtain ⟨z,hz,hzb,hzlt,hzg⟩:=ia ht.2.1 h x hxLegal hx
                refine ⟨z,hz,hzb,?_,?_⟩
                · rw [branch]
                  simp [h,hb,principal,rawBefore,hzlt]
                · intro u hu hule y hy
                  rcases hzg u hu hule y hy with hy|hy
                  · have hut:=tagLeLt e hu hm ht.1 hule hb
                    have hiu:=tagAsymm e hu ht.1 hut
                    exact .inl (by simp [generators,hiu,hy])
                  · exact .inr hy
          · have hf:I.before ν i=false:=Bool.eq_false_iff.mpr hb
            simp [h,Domain.collapse,hf] at hd

#print axioms highThreshold
end NativeLongAsk.OrderSemantic.OrbitPosition
