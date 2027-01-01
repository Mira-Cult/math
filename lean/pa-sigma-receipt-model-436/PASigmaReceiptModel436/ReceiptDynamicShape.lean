import PASigmaReceiptModel436.ReceiptFixedInversion

/-! Inversion at literal raw constructor codes without requiring the
subformula or term code to be a standard numeral. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge SigmaWitness
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
local notation "⟦" f "," n "⟧" => at1 f n
attribute [local instance] Classical.propDecidable
private theorem pairEqM (a b c d : M) : pairN a b=pairN c d ↔ a=c ∧ b=d := by
  constructor
  · intro h
    exact ⟨by simpa only [fstPair] using congrArg Aperture.PRA.Packed.F h,
      by simpa only [sndPair] using congrArg Aperture.PRA.Packed.G h⟩
  · rintro ⟨rfl,rfl⟩;rfl
private theorem litEqM (a b : Nat) : ((lit a:M)=lit b) ↔ a=b :=
  ⟨litInjective _ _,fun h=>congrArg lit h⟩

def atomCodeM (l n : Bool) (a b : M) := if n then negM (atomM (if l then 1 else 0) a b) else atomM (if l then 1 else 0) a b
def binaryCodeM (d : Bool) (a b : M) := if d then orM a b else andM a b

def RawHas (f e : M) : Prop := ∃r,acceptedM r ∧ ⟦mode I,r⟧=O ∧ ⟦form I,r⟧=f ∧ ⟦env I,r⟧=e

theorem rawView (f e : M) (h : RawHas f e) : TruthView f e := by
  obtain ⟨r,ha,hm,hf,he⟩:=h
  have hv:=truthView r ha hm
  rwa [hf,he] at hv

theorem atomOnlyRaw (l n : Bool) (t u e : M) (h : TruthView (atomCodeM l n t u) e) :
    atomTruth l n (at2 termEvalPR t e) (at2 termEvalPR u e) := by
  cases h with
  | atom l' n' a b hf ht =>
    cases l <;> cases n <;> cases l' <;> cases n' <;>
      simp [atomCodeM,atomM,negM,pairEqM,litEqM] at hf
    all_goals obtain ⟨rfl,rfl⟩:=hf;exact ht
  | binary d a b hf ha hb ht =>
    cases l <;> cases n <;> cases d <;>
      simp [atomCodeM,atomM,negM,impM,andM,orM,pairEqM,litEqM] at hf
  | existential x v a hf ha hm hu =>
    cases l <;> cases n <;>
      simp [atomCodeM,atomM,negM,allM,exM,pairEqM,litEqM] at hf
  | universal x b a rows hf hc =>
    cases l <;> cases n <;>
      simp [atomCodeM,atomM,negM,allM,boundedM,pairEqM,litEqM] at hf

theorem binaryOnlyRaw (d : Bool) (p q e : M) (h : TruthView (binaryCodeM d p q) e) :
    if d then RawHas p e∨RawHas q e else RawHas p e∧RawHas q e := by
  cases h with
  | atom l n a b hf ht =>
    cases d <;> cases l <;> cases n <;>
      simp [binaryCodeM,atomM,negM,impM,andM,orM,pairEqM,litEqM] at hf
  | binary d' a b hf ha hb ht =>
    cases d <;> cases d' <;>
      simp [binaryCodeM,andM,orM,impM,negM,pairEqM,litEqM] at hf
    · simp only [runIM] at hf
      obtain ⟨af,bf⟩:=hf
      exact ⟨⟨a,ht.1.1,ht.1.2.1,af.symm,ht.1.2.2⟩,⟨b,ht.2.1,ht.2.2.1,bf.symm,ht.2.2.2⟩⟩
    · simp only [runIM] at hf
      obtain ⟨af,bf⟩:=hf
      exact ht.imp (fun h=>⟨a,h.1,h.2.1,af.symm,h.2.2⟩) (fun h=>⟨b,h.1,h.2.1,bf.symm,h.2.2⟩)
  | existential x v a hf ha hm hu =>
    cases d <;> simp [binaryCodeM,andM,orM,impM,negM,allM,exM,pairEqM,litEqM] at hf
  | universal x b a rows hf hc =>
    cases d <;> simp [binaryCodeM,andM,orM,impM,negM,allM,boundedM,pairEqM,litEqM] at hf

theorem exOnlyRaw (x p e : M) (h : TruthView (exM x p) e) :
    ∃ v f : M, RawHas p f ∧ envRel x v e f := by
  cases h with
  | atom l n a b hf ht =>
    cases l <;> cases n <;> simp [exM,allM,atomM,negM,pairEqM,litEqM] at hf
  | binary d a b hf ha hb ht =>
    cases d <;> simp [exM,allM,andM,orM,impM,negM,pairEqM,litEqM] at hf
  | existential x' v a hf ha hm hu =>
    simp [exM,allM,negM,pairEqM,litEqM] at hf
    simp only [runIM] at hf
    obtain ⟨rfl,af⟩:=hf
    exact ⟨v,⟦env I,a⟧,⟨a,ha,hm,af.symm,rfl⟩,hu⟩
  | universal x' b a rows hf hc =>
    simp [exM,allM,boundedM,negM,pairEqM,litEqM] at hf

theorem allOnlyRaw (x b p e : M) (h : TruthView (boundedM x b p) e) :
    ∀ i : M, i<ₚ at2 termEvalPR b e → ∃ f, RawHas p f ∧ envRel x i e f := by
  cases h with
  | atom l n a b' hf ht =>
    cases l <;> cases n <;> simp [boundedM,allM,atomM,negM,impM,pairEqM,litEqM] at hf
  | binary d a b' hf ha hb ht =>
    cases d <;> simp [boundedM,allM,andM,orM,impM,negM,pairEqM,litEqM] at hf
  | existential x' v a hf ha hm hu =>
    simp [boundedM,allM,exM,negM,pairEqM,litEqM] at hf
  | universal x' b' a rows hf hc =>
    simp [boundedM,allM,atomM,impM,pairEqM,litEqM] at hf
    simp only [runIM] at hf
    obtain ⟨rfl,⟨_,rfl⟩,af⟩:=hf
    intro i hi
    let c:=at2 wordGetDPR i rows
    obtain ⟨ca,cm,cf,cu⟩:=hc i hi
    exact ⟨⟦env I,c⟧,⟨c,ca,cm,cf.trans af.symm,rfl⟩,cu⟩

#print axioms atomOnlyRaw
#print axioms allOnlyRaw
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
