import OrdinalAnalysisAdaptersOrbitPositions436.IterativeLegalDescent
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
namespace NativeLongAsk.OrderSemantic.OrbitPosition

def TagLe (I:Index)(i j:Nat):Prop:=i=j∨I.before i j=true

structure ImmediateSuccessors {I:Index}(C:CoherentTags I):Prop where
  cover : ∀ i μ,I.valid i=true→C.kind i=.succ μ→∀ j,I.valid j=true→
    I.before j i=true→TagLe I j μ

theorem tagLeTrans {I:Index}(e:Encoding I){i j k:Nat}
    (hi:I.valid i=true)(hj:I.valid j=true)(hk:I.valid k=true)
    (h:TagLe I i j)(q:TagLe I j k):TagLe I i k:=by
  rcases h with rfl|h
  · exact q
  rcases q with rfl|q
  · exact .inr h
  exact .inr (tagTrans e hi hj hk h q)

theorem tagLeLt {I:Index}(e:Encoding I){i j k:Nat}
    (hi:I.valid i=true)(hj:I.valid j=true)(hk:I.valid k=true)
    (h:TagLe I i j)(q:I.before j k=true):I.before i k=true:=by
  rcases h with rfl|h
  · exact q
  exact tagTrans e hi hj hk h q

theorem tagLtLe {I:Index}(e:Encoding I){i j k:Nat}
    (hi:I.valid i=true)(hj:I.valid j=true)(hk:I.valid k=true)
    (h:I.before i j=true)(q:TagLe I j k):I.before i k=true:=by
  rcases q with rfl|q
  · exact h
  exact tagTrans e hi hj hk h q

theorem outerWiden {I:Index}(e:Encoding I){i j:Nat}(hi:I.valid i=true)(hj:I.valid j=true)
    (h:TagLe I i j)(t:RawTerm)(ht:rawLabels I t)(hb:OuterBound I i t):OuterBound I j t:=by
  induction t with
  | zero=>trivial
  | cons k a t ia it=>
    exact ⟨tagLeTrans e ht.1 hi hj hb.1 h,it ht.2.2 hb.2⟩

theorem leadingBound {I:Index}(e:Encoding I){i:Nat}{a t:RawTerm}
    (h:rawLegal I (.cons i a t)=true):OuterBound I i (.cons i a t):=by
  induction t generalizing i a with
  | zero=>exact ⟨.inl rfl,trivial⟩
  | cons j b t ihb iht=>
    obtain ⟨hi,ha,ht,hga,hh⟩:=legalParts h
    have hj:= (legalParts ht).1
    have hle:TagLe I j i:=by
      simp [headOK] at hh
      rcases hh with h|⟨h,_⟩
      · exact .inr h
      · exact .inl h
    exact ⟨.inl rfl,outerWiden e hj hi hle _ (rawLegalLabels _ ht) (iht ht)⟩

def appendUnit (I:Index):RawTerm→RawTerm
 | .zero=>unit I
 | .cons i a t=>.cons i a (appendUnit I t)

theorem appendUnitStrict (I:Index)(t:RawTerm):rawBefore I t (appendUnit I t)=true:=by
  induction t with
  | zero=>simp [appendUnit,unit,principal,rawBefore]
  | cons i a t ia it=>exact rawPrefix I i a it

theorem appendUnitLegal {I:Index}(C:CoherentTags I)(_e:Encoding I)(t:RawTerm)
    (h:rawLegal I t=true):rawLegal I (appendUnit I t)=true:=by
  induction t with
  | zero=>exact legalZeroPrincipal C.bottomValid
  | cons i a t ia it=>
    obtain ⟨hi,ha,ht,hga,hh⟩:=legalParts h
    apply legalMake hi ha (it ht) hga
    cases t with
    | cons j b t=>exact hh
    | zero=>
      rcases C.min i hi with rfl|h
      · have hn:rawBefore I a .zero=false:=by cases a <;>simp [rawBefore]
        simp [appendUnit,unit,principal,headOK,hn]
      · simp [appendUnit,unit,principal,headOK,h]

theorem appendUnitBound {I:Index}(C:CoherentTags I){μ:Nat}(hm:I.valid μ=true)
    (t:RawTerm)(ht:OuterBound I μ t):OuterBound I μ (appendUnit I t):=by
  induction t with
  | zero=>
    refine ⟨?_,trivial⟩
    rcases C.min μ hm with e|h
    · exact .inl e.symm
    · exact .inr h
  | cons i a t ia it=>exact ⟨ht.1,it ht.2⟩

theorem appendUnitGens {I:Index}(u:Nat)(t:RawTerm){x:RawTerm}
    (hx:x∈generators I u (appendUnit I t)):x∈generators I u t∨x=.zero:=by
  induction t with
  | zero=>exact .inr (principalZeroGen I.bottom u hx)
  | cons i a t ia it=>
    rw [appendUnit,generators] at hx
    rcases List.mem_append.mp hx with hx|hx
    · exact .inl (List.mem_append_left _ hx)
    · rcases it hx with hx|hx
      · exact .inl (List.mem_append_right _ hx)
      · exact .inr hx

/-- Strictly below a zero-argument principal means a smaller leading tag,
or zero. -/
theorem belowZeroPrincipal {I:Index}(e:Encoding I){i j:Nat}{a t:RawTerm}
    (hi:I.valid i=true)(h:rawBefore I (.cons j a t) (principal i .zero)=true):
    I.before j i=true:=by
  rcases rawConsLeParts (.inr h) with h|⟨h,q⟩
  · exact h
  · rcases q with q|⟨q,r⟩
    · cases a <;>simp [rawBefore] at q
    · subst a
      rcases r with r|r
      · subst t
        subst j
        exact False.elim (rawIrrefl e (a:=.cons i .zero .zero) ⟨hi,trivial,trivial⟩ h)
      · cases t <;>simp [rawBefore] at r

/-- Strict interval beneath a principal: if the leading tag is not smaller,
its leading argument is strictly smaller. -/
theorem belowPrincipalParts {I:Index}(e:Encoding I){i j:Nat}{a b t:RawTerm}
    (hi:I.valid i=true)(ha:rawLabels I a)
    (h:rawBefore I (.cons j b t) (principal i a)=true):
    I.before j i=true∨(j=i∧rawBefore I b a=true):=by
  rcases rawConsLeParts (.inr h) with h|⟨he,q⟩
  · exact .inl h
  · rcases q with q|⟨q,r⟩
    · exact .inr ⟨he,q⟩
    · subst j;subst b
      rcases r with r|r
      · subst t;exact False.elim (rawIrrefl e (a:=.cons i a .zero) ⟨hi,ha,trivial⟩ h)
      · cases t <;>simp [rawBefore] at r

#print axioms appendUnitLegal
#print axioms belowPrincipalParts
end NativeLongAsk.OrderSemantic.OrbitPosition
