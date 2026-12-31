import OrdinalAnalysisAdaptersAggregate436.AdmissionReceiptPR
import ArithmeticCoding.LeastReceipt
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis
open Aperture.Bridge Aperture.Code Aperture.KB
open Aperture.Batch (encode decode decoded encoded)
open ReceiptSyntax

def admissionPairPR : PR 2 :=
  eqIf (one admissionReceiptPR (.proj 0)) (constant 1)
    (eqIf (one first (one pred (.proj 0))) (.proj 1) (constant 1) .zero) .zero

theorem admissionPairExact (r q : Nat) :
    test admissionPairPR r q=1 ↔ unary admissionReceiptPR r=1 ∧ receiptTask r=q := by
  unfold admissionPairPR test
  simp only [runEq,runOne,runConstant,runFirst,runPred,PR.eval,cons]
  change (if unary admissionReceiptPR r=1 then if receiptTask r=q then 1 else 0 else 0)=1 ↔ _
  by_cases h:unary admissionReceiptPR r=1 <;> by_cases hq:receiptTask r=q <;> simp [h,hq]

def leastAdmission (r q : Nat) : Prop := test (leastAccept admissionPairPR) r q=1

theorem leastAdmissionSound {r q : Nat} (h : leastAdmission r q) :
    unary admissionReceiptPR r=1 ∧ receiptTask r=q :=
  (admissionPairExact _ _).mp ((leastAcceptExact _ _ _).mp h).1

theorem leastAdmissionExists (q : Nat) (h : ∃ r,unary admissionReceiptPR r=1 ∧ receiptTask r=q) :
    ∃ r,leastAdmission r q :=
  leastAcceptExists _ _ (by obtain ⟨r,hr⟩:=h;exact ⟨r,(admissionPairExact _ _).mpr hr⟩)

def positionValidPR (value : Nat) : PR 1 :=
  chooseZero (one addressSyntaxValidPR (fst root)) .zero
    (two (leastAccept admissionPairPR) (snd root) (tagN 0 (pair (num value) (fst root))))

theorem positionValidEval (value z : Nat) :
    unary (positionValidPR value) z =
      if unary addressSyntaxValidPR (decode z).1=0 then 0 else
      test (leastAccept admissionPairPR) (decode z).2 (tagged 0 (encode value (decode z).1)) := by
  unfold positionValidPR unary
  rw [runChoose]
  change (if unary (one addressSyntaxValidPR (fst root)) z=0 then 0 else
    unary (two (leastAccept admissionPairPR) (snd root) (tagN 0 (pair (num value) (fst root)))) z)=_
  simp only [unaryOne,unaryTwo,runFst,runSnd,runRoot,runTagN,runPairE,runNum]
  rfl

theorem positionValidExact (value z : Nat) :
    unary (positionValidPR value) z=1 ↔
      unary addressSyntaxValidPR (decode z).1=1 ∧ leastAdmission (decode z).2 (tagged 0 (encode value (decode z).1)) := by
  rw [positionValidEval,addressSyntaxValidExact]
  unfold canonicalBit
  cases h : Address.decode (decode z).1 <;> simp [leastAdmission]

abbrev ReceiptPosition (v : Value) := {z : Nat // unary (positionValidPR (valueCode (eraseVal v))) z=1}

def ReceiptPosition.addr {v : Value} (z : ReceiptPosition v) : Nat := (decode z.val).1

theorem ReceiptPosition.admitted {v : Value} (z : ReceiptPosition v) :
    NumericAdmits v z.addr := by
  obtain ⟨ha,hr⟩ := (positionValidExact _ _).mp z.property
  obtain ⟨a,hcode⟩ := (addressSyntaxOne _).mp ha
  have hq := leastAdmissionSound hr
  rw [←hcode] at hq
  exact ⟨a,(Address.decodeExact _ _).mpr hcode,(numericAdmissionExact v a).mpr ⟨_,hq⟩⟩

theorem ReceiptPosition.addrInjective {v : Value} (a b : ReceiptPosition v)
    (h : a.addr=b.addr) : a=b := by
  obtain ⟨_,ha⟩ := (positionValidExact _ _).mp a.property
  obtain ⟨_,hb⟩ := (positionValidExact _ _).mp b.property
  change (decode a.val).1=(decode b.val).1 at h
  rw [h] at ha
  have he := leastAcceptUnique ha hb
  apply Subtype.ext
  rw [←encoded a.val,←encoded b.val,h,he]

theorem ReceiptPosition.addrSurj {v : Value} (n : Nat) (h : NumericAdmits v n) :
    ∃ z : ReceiptPosition v,z.addr=n := by
  obtain ⟨a,ha,ha'⟩ := h
  have hcode := Address.decodeSound ha
  obtain ⟨r,hr⟩ := leastAdmissionExists (tagged 0 (encode (valueCode (eraseVal v)) n))
    (by rw [←hcode];exact (numericAdmissionExact v a).mp ha')
  let z := encode n r
  have hz : unary (positionValidPR (valueCode (eraseVal v))) z=1 := by
    rw [positionValidExact]
    simp [z,decoded,hr,addressSyntaxOne]
    exact ⟨a,hcode⟩
  exact ⟨⟨z,hz⟩,by simp [ReceiptPosition.addr,z,decoded]⟩

def AddressRep.receiptOrder {v : Value} {A : RelationalOrder.{0}} (e : AddressRep v A) :
    RelationalOrder.{0} where
  Carrier := ReceiptPosition v
  lt a b := Address.numericBefore a.addr b.addr=true
  irrefl a h := e.numericOrder.irrefl ⟨a.addr,a.admitted⟩ h
  trans a b c h k := e.numericOrder.trans ⟨a.addr,a.admitted⟩ ⟨b.addr,b.admitted⟩ ⟨c.addr,c.admitted⟩ h k
  total a b := by
    rcases e.numericOrder.total ⟨a.addr,a.admitted⟩ ⟨b.addr,b.admitted⟩ with h|h|h
    · exact .inl (ReceiptPosition.addrInjective a b (congrArg Subtype.val h))
    · exact .inr (.inl h)
    · exact .inr (.inr h)

def AddressRep.receiptEmbedding {v : Value} {A : RelationalOrder.{0}} (e : AddressRep v A) :
    RelationalEmbedding e.receiptOrder e.numericOrder where
  embed a := ⟨a.addr,a.admitted⟩
  injective a b h := ReceiptPosition.addrInjective a b (congrArg Subtype.val h)
  exact _ _ := Iff.rfl

theorem AddressRep.receiptSurjective {v : Value} {A : RelationalOrder.{0}} (e : AddressRep v A)
    (y : e.numericOrder.Carrier) : ∃ x,e.receiptEmbedding.embed x=y := by
  obtain ⟨x,hx⟩ := ReceiptPosition.addrSurj y.val y.property
  exact ⟨x,Subtype.ext hx⟩

theorem AddressRep.receiptWF {v : Value} {A : RelationalOrder.{0}} (e : AddressRep v A)
    (h : WellFounded A.lt) : WellFounded e.receiptOrder.lt :=
  InvImage.wf e.receiptEmbedding.embed (e.numericWF h)

/-- Total numerical presentation: invalid codes in numerical order,
then all canonical receipt positions in structural address order. -/
def paddedReceiptBeforePR (value : Nat) : PR 2 :=
  let a : PR 2 := .proj 0
  let b : PR 2 := .proj 1
  let valid := fun x=>one (positionValidPR value) x
  chooseZero (valid a)
    (chooseZero (valid b) (ltIf a b (constant 1) .zero) (constant 1))
    (chooseZero (valid b) .zero (two addressTotalComparePR (one first a) (one first b)))

theorem leastAcceptBit (p : PR 2) (r q : Nat) : test (leastAccept p) r q=0 ∨ test (leastAccept p) r q=1 := by
  have e : test (leastAccept p) r q = (if test p r q=1 then if test (earlierAccept p) r q=0 then 1 else 0 else 0) := by
    unfold leastAccept test
    rw [runEq,runConstant,runChoose,runConstant]
    rfl
  rw [e]
  by_cases h:test p r q=1 <;> by_cases k:test (earlierAccept p) r q=0 <;> simp [h,k]

theorem positionValidBit (value z : Nat) :
    unary (positionValidPR value) z=0 ∨ unary (positionValidPR value) z=1 := by
  rw [positionValidEval]
  split
  · exact .inl rfl
  · exact leastAcceptBit _ _ _

def paddedReceiptLT (value a b : Nat) : Prop :=
    (unary (positionValidPR value) a=0 ∧ unary (positionValidPR value) b=0 ∧ a<b) ∨
    (unary (positionValidPR value) a=0 ∧ unary (positionValidPR value) b=1) ∨
    (unary (positionValidPR value) a=1 ∧ unary (positionValidPR value) b=1 ∧
       Address.numericBefore (decode a).1 (decode b).1=true)

theorem paddedReceiptBeforeExact (value a b : Nat) :
    test (paddedReceiptBeforePR value) a b=1 ↔ paddedReceiptLT value a b := by
  unfold paddedReceiptBeforePR test
  simp only [runChoose,runOne,runLt,runTwo,runConstant,runFirst,PR.eval,cons]
  change (if unary (positionValidPR value) a=0 then if unary (positionValidPR value) b=0 then
    (if a<b then 1 else 0) else 1 else if unary (positionValidPR value) b=0 then 0
    else test addressTotalComparePR (decode a).1 (decode b).1)=1 ↔ _
  rw [addressTotalCompareExact]
  rcases positionValidBit value a with h|h <;> rcases positionValidBit value b with k|k <;>
    simp [paddedReceiptLT,h,k]

theorem AddressRep.paddedReceiptWF {v : Value} {A : RelationalOrder.{0}} (e : AddressRep v A)
    (hA : WellFounded A.lt) : WellFounded (paddedReceiptLT (valueCode (eraseVal v))) := by
  let value:=valueCode (eraseVal v)
  have invalid : ∀ n,unary (positionValidPR value) n=0→Acc (paddedReceiptLT value) n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      constructor
      intro a ha
      rcases ha with ⟨ha,_,hlt⟩|⟨_,h⟩|⟨_,h,_⟩
      · exact ih a hlt ha
      · exact False.elim (by omega)
      · exact False.elim (by omega)
  have valid : ∀ z : ReceiptPosition v,Acc (paddedReceiptLT value) z.val := by
    intro z
    induction z using (e.receiptWF hA).induction with
    | h z ih =>
      constructor
      intro a ha
      rcases ha with ⟨_,h,_⟩|⟨h,_⟩|⟨h,_,hlt⟩
      · have hz := z.property
        change unary (positionValidPR value) z.val=1 at hz
        exact False.elim (by omega)
      · exact invalid a h
      · exact ih ⟨a,h⟩ hlt
  constructor
  intro n
  rcases positionValidBit value n with h|h
  · exact invalid n h
  · exact valid ⟨n,h⟩

theorem AddressRep.paddedPRWF {v : Value} {A : RelationalOrder.{0}} (e : AddressRep v A)
    (hA : WellFounded A.lt) :
    WellFounded (fun a b=>test (paddedReceiptBeforePR (valueCode (eraseVal v))) a b=1) :=
  Subrelation.wf (fun h=>(paddedReceiptBeforeExact _ _ _).mp h) (e.paddedReceiptWF hA)

def AddressRep.paddedOrder {v : Value} {A : RelationalOrder.{0}} (e : AddressRep v A) :
    RelationalOrder.{0} where
  Carrier := Nat
  lt := paddedReceiptLT (valueCode (eraseVal v))
  irrefl a h := by
    rcases h with ⟨_,_,h⟩|⟨h,k⟩|⟨h,_,k⟩
    · omega
    · omega
    · exact e.receiptOrder.irrefl ⟨a,h⟩ k
  trans a b c h k := by
    rcases h with ⟨ha,hb,h⟩|⟨ha,hb⟩|⟨ha,hb,h⟩ <;>
      rcases k with ⟨gb,gc,k⟩|⟨gb,gc⟩|⟨gb,gc,k⟩
    all_goals try exact False.elim (by omega)
    · exact .inl ⟨ha,gc,by omega⟩
    · exact .inr (.inl ⟨ha,gc⟩)
    · exact .inr (.inl ⟨ha,gc⟩)
    · exact .inr (.inr ⟨ha,gc,e.receiptOrder.trans ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,gc⟩ h k⟩)
  total a b := by
    rcases positionValidBit (valueCode (eraseVal v)) a with ha|ha <;>
      rcases positionValidBit (valueCode (eraseVal v)) b with hb|hb
    · rcases Nat.lt_trichotomy a b with h|h|h
      · exact .inr (.inl (.inl ⟨ha,hb,h⟩))
      · exact .inl h
      · exact .inr (.inr (.inl ⟨hb,ha,h⟩))
    · exact .inr (.inl (.inr (.inl ⟨ha,hb⟩)))
    · exact .inr (.inr (.inr (.inl ⟨hb,ha⟩)))
    · rcases e.receiptOrder.total ⟨a,ha⟩ ⟨b,hb⟩ with h|h|h
      · exact .inl (congrArg Subtype.val h)
      · exact .inr (.inl (.inr (.inr ⟨ha,hb,h⟩)))
      · exact .inr (.inr (.inr (.inr ⟨hb,ha,h⟩)))

theorem AddressRep.paddedOrderExact {v : Value} {A : RelationalOrder.{0}} (e : AddressRep v A)
    (a b : Nat) : test (paddedReceiptBeforePR (valueCode (eraseVal v))) a b=1 ↔ e.paddedOrder.lt a b :=
  paddedReceiptBeforeExact _ _ _

def AddressRep.validIntoPadded {v : Value} {A : RelationalOrder.{0}} (e : AddressRep v A) :
    RelationalEmbedding e.receiptOrder e.paddedOrder where
  embed x := x.val
  injective _ _ h := Subtype.ext h
  exact a b := by
    change paddedReceiptLT (valueCode (eraseVal v)) a.val b.val ↔ Address.numericBefore a.addr b.addr=true
    simp [paddedReceiptLT,a.property,b.property,ReceiptPosition.addr]

#print axioms AddressRep.paddedOrderExact
#print axioms AddressRep.validIntoPadded
#print axioms AddressRep.paddedPRWF
#print axioms positionValidExact
#print axioms AddressRep.receiptSurjective
#print axioms AddressRep.receiptWF
#print axioms paddedReceiptBeforeExact
end NativeLongAsk.OrderSemantic