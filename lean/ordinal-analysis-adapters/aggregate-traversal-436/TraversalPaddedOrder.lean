import TraversalStageOrderIso

set_option autoImplicit false
set_option maxHeartbeats 150000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.TraversalPositionHost
open NativeLongAsk NativeLongAsk.OrderSemantic.TraversalPathHost
open NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.TraversalPosition
open NativeQuery.NativeAnnotationErasure Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
open NativeQuery.RawSourceOrder NativeLongAsk.ReceiptProofPlan.Numeric OrdinalAnalysis

attribute [local irreducible] validReceipt leastPosition validPosition addressComparePR paddedPositionBefore canonName

def Valid (q r : Nat) := unary (validPosition q) r=1

def ValidCarrier (q : Nat) := {r : Nat // Valid q r}

def ValidLT (q : Nat) (a b : ValidCarrier q) := test (paddedPositionBefore q) a.val b.val=1

noncomputable def nameValid {v : Value} {A : RelationalOrder.{0}} (hm : Meaning v A)
    {t : Term} (ht : TraversalPathHost.Realizes t (eraseVal v)) (a : {a : Address // Admits v a}) :
    ValidCarrier (code t) :=
  ⟨canonName hm ht a,validCanon (canonNameSpec hm ht a)⟩

theorem nameValidSurj {v : Value} {A : RelationalOrder.{0}} (hm : Meaning v A)
    {t : Term} (ht : TraversalPathHost.Realizes t (eraseVal v)) (r : ValidCarrier (code t)) :
    ∃ a,nameValid hm ht a=r := by
  have hr : unary (validPosition (code t)) r.val=1 := r.property
  obtain ⟨a,ha⟩ := canonNameSurjective hm ht hr
  refine ⟨a,Subtype.ext ?_⟩
  change canonName hm ht a=r.val
  exact ha

theorem nameValidExact {v : Value} {A : RelationalOrder.{0}} (hm : Meaning v A)
    {t : Term} (ht : TraversalPathHost.Realizes t (eraseVal v)) (a b : {a : Address // Admits v a}) :
    ValidLT (code t) (nameValid hm ht a) (nameValid hm ht b) ↔ Address.before a.val b.val=true := by
  change test (paddedPositionBefore (code t)) (canonName hm ht a) (canonName hm ht b)=1 ↔ _
  exact canonNameExact hm ht a b

noncomputable def validOrder {v : Value} {A : RelationalOrder.{0}} (hm : Meaning v A)
    {t : Term} (ht : TraversalPathHost.Realizes t (eraseVal v)) : RelationalOrder.{0} where
  Carrier := ValidCarrier (code t)
  lt := ValidLT (code t)
  irrefl r h := by
    let e:=Classical.choice hm.addressRep
    obtain ⟨a,rfl⟩ := nameValidSurj hm ht r
    exact e.order.irrefl a ((nameValidExact hm ht a a).mp h)
  trans r s u h k := by
    let e:=Classical.choice hm.addressRep
    obtain ⟨a,rfl⟩ := nameValidSurj hm ht r
    obtain ⟨b,rfl⟩ := nameValidSurj hm ht s
    obtain ⟨c,rfl⟩ := nameValidSurj hm ht u
    exact (nameValidExact hm ht a c).mpr (e.order.trans a b c
      ((nameValidExact hm ht a b).mp h) ((nameValidExact hm ht b c).mp k))
  total r s := by
    let e:=Classical.choice hm.addressRep
    obtain ⟨a,rfl⟩ := nameValidSurj hm ht r
    obtain ⟨b,rfl⟩ := nameValidSurj hm ht s
    rcases e.order.total a b with eq|h|h
    · exact .inl (congrArg (nameValid hm ht) eq)
    · exact .inr (.inl ((nameValidExact hm ht a b).mpr h))
    · exact .inr (.inr ((nameValidExact hm ht b a).mpr h))

def PaddedLT (q a b : Nat) :=
    (¬Valid q a ∧ ¬Valid q b ∧ a<b) ∨
    (¬Valid q a ∧ Valid q b) ∨
    (Valid q a ∧ Valid q b ∧ test addressComparePR (receiptAddr a) (receiptAddr b)=1)


theorem paddedExact (q a b : Nat) :
    test (paddedPositionBefore q) a b=1 ↔ PaddedLT q a b := by
  unfold test paddedPositionBefore PaddedLT Valid
  simp only [runEq,runConstant,runOne,runTwo,proj0Host,proj1Host,less,ra,receiptRow,receiptWord,
    receiptIndex,runFirst,runSecond,fieldEval,rowEval,receiptAddr,aH,ltBit,runLt,show ∀ xs : Fin 2→Nat, (PR.zero:PR 2).eval xs=0 from fun _=>rfl]
  change (if unary (validPosition q) a=1 then if unary (validPosition q) b=1 then
      test addressComparePR (receiptAddr a) (receiptAddr b) else 0 else
      if unary (validPosition q) b=1 then 1 else if a<b then 1 else 0)=1 ↔ _
  by_cases ha : unary (validPosition q) a=1 <;> by_cases hb : unary (validPosition q) b=1 <;>
    by_cases hab : a<b <;> simp [ha,hb,hab] <;> rfl

theorem paddedBit {v : Value} {A : RelationalOrder.{0}} (hm : Meaning v A)
    {t : Term} (ht : TraversalPathHost.Realizes t (eraseVal v)) (a b : Nat) :
    test (paddedPositionBefore (code t)) a b=0 ∨ test (paddedPositionBefore (code t)) a b=1 := by
  have validAddr : ∀ r, Valid (code t) r → ∃ x : Address, x.code=receiptAddr r := by
    intro r hr
    obtain ⟨z,hz⟩ := canonNameSurjective hm ht hr
    exact ⟨z.val,by rw [←hz,leastAddr (canonNameSpec hm ht z)]⟩
  have e : test (paddedPositionBefore (code t)) a b=
      (if unary (validPosition (code t)) a=1 then if unary (validPosition (code t)) b=1 then
        test addressComparePR (receiptAddr a) (receiptAddr b) else 0 else
        if unary (validPosition (code t)) b=1 then 1 else if a<b then 1 else 0) := by
    unfold test paddedPositionBefore
    simp only [runEq,runConstant,runOne,runTwo,proj0Host,proj1Host,less,ra,receiptRow,receiptWord,
      receiptIndex,runFirst,runSecond,fieldEval,rowEval,receiptAddr,aH,ltBit,runLt,
      show ∀ xs : Fin 2→Nat, (PR.zero:PR 2).eval xs=0 from fun _=>rfl]
    try rfl
  rw [e]
  by_cases ha : Valid (code t) a <;> by_cases hb : Valid (code t) b
  · have h1 : unary (validPosition (code t)) a=1 := ha
    have h2 : unary (validPosition (code t)) b=1 := hb
    obtain ⟨x,hx⟩ := validAddr a ha
    obtain ⟨y,hy⟩ := validAddr b hb
    rw [ite_eq_left h1,ite_eq_left h2,←hx,←hy,addressComparePRExact]
    cases x.before y <;> simp
  · have h1 : unary (validPosition (code t)) a=1 := ha
    have h2 : unary (validPosition (code t)) b≠1 := hb
    rw [ite_eq_left h1,ite_eq_right h2]
    exact .inl rfl
  · have h1 : unary (validPosition (code t)) a≠1 := ha
    have h2 : unary (validPosition (code t)) b=1 := hb
    rw [ite_eq_right h1,ite_eq_left h2]
    exact .inr rfl
  · have h1 : unary (validPosition (code t)) a≠1 := ha
    have h2 : unary (validPosition (code t)) b≠1 := hb
    rw [ite_eq_right h1,ite_eq_right h2]
    by_cases h:a<b <;> simp [h]

theorem validCompareIff {q a b : Nat} (ha : Valid q a) (hb : Valid q b) :
    test addressComparePR (receiptAddr a) (receiptAddr b)=1 ↔
      ValidLT q ⟨a,ha⟩ ⟨b,hb⟩ := by
  change _ ↔ test (paddedPositionBefore q) a b=1
  rw [validCompare ha hb]

noncomputable def paddedOrder {v : Value} {A : RelationalOrder.{0}} (hm : Meaning v A)
    {t : Term} (ht : TraversalPathHost.Realizes t (eraseVal v)) : RelationalOrder.{0} where
  Carrier := Nat
  lt := PaddedLT (code t)
  irrefl a h := by
    rcases h with ⟨_,_,h⟩|⟨ha,hb⟩|⟨ha,_,h⟩
    · omega
    · exact ha hb
    · exact (validOrder hm ht).irrefl ⟨a,ha⟩ ((validCompareIff ha ha).mp h)
  trans a b c h k := by
    rcases h with ⟨ha,hb,h⟩|⟨ha,hb⟩|⟨ha,hb,h⟩ <;>
      rcases k with ⟨gb,gc,k⟩|⟨gb,gc⟩|⟨gb,gc,k⟩
    all_goals try exact False.elim (hb gb)
    all_goals try exact False.elim (gb hb)
    · exact .inl ⟨ha,gc,by omega⟩
    · exact .inr (.inl ⟨ha,gc⟩)
    · exact .inr (.inl ⟨ha,gc⟩)
    · exact .inr (.inr ⟨ha,gc,(validCompareIff ha gc).mpr
        ((validOrder hm ht).trans ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,gc⟩
          ((validCompareIff ha hb).mp h) ((validCompareIff gb gc).mp k))⟩)
  total a b := by
    classical
    by_cases ha : Valid (code t) a <;> by_cases hb : Valid (code t) b
    · rcases (validOrder hm ht).total ⟨a,ha⟩ ⟨b,hb⟩ with eq|h|h
      · exact .inl (congrArg Subtype.val eq)
      · exact .inr (.inl (.inr (.inr ⟨ha,hb,(validCompareIff ha hb).mpr h⟩)))
      · exact .inr (.inr (.inr (.inr ⟨hb,ha,(validCompareIff hb ha).mpr h⟩)))
    · exact .inr (.inr (.inr (.inl ⟨hb,ha⟩)))
    · exact .inr (.inl (.inr (.inl ⟨ha,hb⟩)))
    · rcases Nat.lt_trichotomy a b with h|h|h
      · exact .inr (.inl (.inl ⟨ha,hb,h⟩))
      · exact .inl h
      · exact .inr (.inr (.inl ⟨hb,ha,h⟩))

theorem paddedOrderExact {v : Value} {A : RelationalOrder.{0}} (hm : Meaning v A)
    {t : Term} (ht : TraversalPathHost.Realizes t (eraseVal v)) (a b : Nat) :
    test (paddedPositionBefore (code t)) a b=1 ↔ (paddedOrder hm ht).lt a b :=
  paddedExact _ _ _

def validIntoPadded {v : Value} {A : RelationalOrder.{0}} (hm : Meaning v A)
    {t : Term} (ht : TraversalPathHost.Realizes t (eraseVal v)) :
    RelationalEmbedding (validOrder hm ht) (paddedOrder hm ht) where
  embed x := x.val
  injective _ _ h := Subtype.ext h
  exact a b := (paddedOrderExact hm ht a.val b.val).symm

theorem validOrderWF {v : Value} {A : RelationalOrder.{0}} (hm : Meaning v A)
    {t : Term} (ht : TraversalPathHost.Realizes t (eraseVal v)) :
    WellFounded (validOrder hm ht).lt := by
  classical
  let e:=Classical.choice hm.addressRep
  let f : ValidCarrier (code t) → e.order.Carrier := fun r=>Classical.choose (nameValidSurj hm ht r)
  have hf : ∀ r,nameValid hm ht (f r)=r := fun r=>Classical.choose_spec (nameValidSurj hm ht r)
  have fw : WellFounded e.order.lt := e.wf hm.wf
  apply Subrelation.wf (r:=InvImage e.order.lt f) _ (InvImage.wf f fw)
  intro r s h
  change e.order.lt (f r) (f s)
  apply (nameValidExact hm ht (f r) (f s)).mp
  rw [hf,hf]
  exact h

theorem paddedOrderWF {v : Value} {A : RelationalOrder.{0}} (hm : Meaning v A)
    {t : Term} (ht : TraversalPathHost.Realizes t (eraseVal v)) :
    WellFounded (paddedOrder hm ht).lt := by
  let q:=code t
  have invalid : ∀ r,¬Valid q r→Acc (PaddedLT q) r := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro hr
      constructor
      intro s hs
      rcases hs with ⟨hs,_,lt⟩|⟨_,e⟩|⟨_,e,_⟩
      · exact ih s lt hs
      · exact (hr e).elim
      · exact (hr e).elim
  have valid : ∀ r : ValidCarrier q,Acc (PaddedLT q) r.val := by
    intro r
    induction r using (validOrderWF hm ht).induction with
    | h r ih =>
      constructor
      intro s hs
      rcases hs with ⟨_,hr,_⟩|⟨hs,_⟩|⟨hs,hr,h⟩
      · exact (hr r.property).elim
      · exact invalid s hs
      · exact ih ⟨s,hs⟩ ((validCompareIff hs hr).mp h)
  constructor
  intro r
  classical
  by_cases hr : Valid q r
  · exact valid ⟨r,hr⟩
  · exact invalid r hr

#print axioms paddedOrderWF
#print axioms paddedBit
#print axioms validOrderWF

#print axioms paddedOrderExact
#print axioms validIntoPadded
end NativeLongAsk.OrderSemantic.TraversalPositionHost
