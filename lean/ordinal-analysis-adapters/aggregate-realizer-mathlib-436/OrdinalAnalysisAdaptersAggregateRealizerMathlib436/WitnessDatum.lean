import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.UniformIndexedWitness
import OrdinalAnalysisAdaptersAggregate436.LogicalRelation
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk Denumerable Encodable
open Aperture.ComputabilityBridge.ExplicitCode

/-- Encoded composition with an independently supplied recursive
evidence transformer. One fixed program computes code composition;
currying it in the transformer is primitive recursive. -/
def composeWitnessRuntime (d w : Nat) : Nat :=
  Encodable.encode (Nat.Partrec.Code.comp (ofNat RCode d) (ofNat RCode w))

theorem composeWitnessRuntimeComp : Computable₂ composeWitnessRuntime := by
  have h : Computable (fun p : Nat×Nat => composeWitnessRuntime p.1 p.2) :=
    Primrec.encode.to_comp.comp
      (Nat.Partrec.Code.primrec₂_comp.to_comp.comp
        ((Computable.ofNat RCode).comp Computable.fst) ((Computable.ofNat RCode).comp Computable.snd))
  exact h.to₂

theorem composeWitnessRuntimeCode : ∃ c : RCode,∀ d w,c.eval (Nat.pair d w)=Part.some (composeWitnessRuntime d w) := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp ((Partrec₂.unpaired').mpr (show Partrec₂ (fun d w=>Part.some (composeWitnessRuntime d w)) from composeWitnessRuntimeComp))
  exact ⟨c,fun d w=>by rw [hc];simp [Nat.unpaired,Nat.unpair_pair]⟩

def composeWitnessCode (d : RCode) : RCode :=
  compIndexMachine.curry (Encodable.encode d)

theorem composeWitnessCodeEval (d : RCode) (w : Nat) :
    (composeWitnessCode d).eval w=Part.some (Encodable.encode (Nat.Partrec.Code.comp d (ofNat RCode w))) := by
  unfold composeWitnessCode
  rw [Nat.Partrec.Code.eval_curry]
  simpa using compIndexEval d (ofNat RCode w)

theorem composeWitnessCodePrim : Primrec composeWitnessCode :=
  Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const _) Primrec.encode

def leftTagCode : RCode := unaryMachine addressLeftPR
def rightTagCode : RCode := unaryMachine addressRightPR
theorem leftTagCodeEval (x : Address) :
    leftTagCode.eval x.code=Part.some (Address.left x).code := (unaryMachineEval _ _).trans (congrArg Part.some (addressLeftPRExact x))
theorem rightTagCodeEval (x : Address) :
    rightTagCode.eval x.code=Part.some (Address.right x).code := (unaryMachineEval _ _).trans (congrArg Part.some (addressRightPRExact x))

theorem leftTagEmbedding (a b : Value) : EffectiveAddressEmbedding a (.add a b) leftTagCode := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    exact ⟨.left x,.left hx,by rw [leftTagCodeEval];exact Part.mem_some _⟩
  · intro x x' y y' hx hx' hy hy' e e'
    rw [leftTagCodeEval] at e e'
    obtain rfl := Address.codeInjective (Part.mem_some_iff.mp e)
    obtain rfl := Address.codeInjective (Part.mem_some_iff.mp e')
    simp [Address.before]
  · intro x x' y y' hx hx' hy hy' e e' h
    rw [leftTagCodeEval] at e e'
    obtain rfl := Address.codeInjective (Part.mem_some_iff.mp e)
    obtain rfl := Address.codeInjective (Part.mem_some_iff.mp e')
    simpa using h

theorem rightTagEmbedding (a b : Value) : EffectiveAddressEmbedding b (.add a b) rightTagCode := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    exact ⟨.right x,.right hx,by rw [rightTagCodeEval];exact Part.mem_some _⟩
  · intro x x' y y' hx hx' hy hy' e e'
    rw [rightTagCodeEval] at e e'
    obtain rfl := Address.codeInjective (Part.mem_some_iff.mp e)
    obtain rfl := Address.codeInjective (Part.mem_some_iff.mp e')
    simp [Address.before]
  · intro x x' y y' hx hx' hy hy' e e' h
    rw [rightTagCodeEval] at e e'
    obtain rfl := Address.codeInjective (Part.mem_some_iff.mp e)
    obtain rfl := Address.codeInjective (Part.mem_some_iff.mp e')
    simpa using h

/-- Realized refinement of the original proper-type dictionary
contract. The source and target validity clauses remain separate.
Each join carries a single actual partial-recursive transformer on
evidence indices, rather than independently choosing output maps. -/
structure WitnessDatum where
  sourceOK : Value → Prop
  targetOK : Value → Prop
  rel : Value → Value → Nat → Prop
  dict : Value
  leftWitness : RCode
  rightWitness : RCode
  source_of_rel : ∀ {a b w},rel a b w → sourceOK a
  target_of_rel : ∀ {a b w},rel a b w → targetOK b
  joinTotal : ∀ {p q},targetOK p → targetOK q → ∃ f r,Apply dict p f ∧ Apply f q r ∧ targetOK r
  joinLeft : ∀ {a p q f r w},rel a p w → targetOK q → Apply dict p f → Apply f q r → 
    ∃ w',w'∈leftWitness.eval w ∧ rel a r w'
  joinRight : ∀ {a p q f r w},targetOK p → rel a q w → Apply dict p f → Apply f q r → 
    ∃ w',w'∈rightWitness.eval w ∧ rel a r w'

def effectiveGroundRel (a b : Value) (w : Nat) : Prop :=
  groundOK a ∧ groundOK b ∧ EffectiveAddressEmbedding a b (ofNat RCode w)

def effectiveGround : WitnessDatum where
  sourceOK := groundOK
  targetOK := groundOK
  rel := effectiveGroundRel
  dict := .plus
  leftWitness := composeWitnessCode leftTagCode
  rightWitness := composeWitnessCode rightTagCode
  source_of_rel h := h.1
  target_of_rel h := h.2.1
  joinTotal := by
    rintro p q ⟨P,hp⟩ ⟨Q,hq⟩
    exact ⟨_,_,.plus _,.plusLeft _ _,_,.add hp hq⟩
  joinLeft := by
    rintro a p q f r w ⟨ha,⟨P,hp⟩,he⟩ ⟨Q,hq⟩ h₁ h₂
    cases h₁;cases h₂
    refine ⟨Encodable.encode (Nat.Partrec.Code.comp leftTagCode (ofNat RCode w)),by rw [composeWitnessCodeEval];exact Part.mem_some _,ha,⟨_,.add hp hq⟩,?_⟩
    simpa using he.comp (leftTagEmbedding p q)
  joinRight := by
    rintro a p q f r w ⟨P,hp⟩ ⟨ha,⟨Q,hq⟩,he⟩ h₁ h₂
    cases h₁;cases h₂
    refine ⟨Encodable.encode (Nat.Partrec.Code.comp rightTagCode (ofNat RCode w)),by rw [composeWitnessCodeEval];exact Part.mem_some _,ha,⟨_,.add hp hq⟩,?_⟩
    simpa using he.comp (rightTagEmbedding p q)

def witnessedArrowSource (A B : WitnessDatum) (v : Value) : Prop :=
  ∀ x,A.sourceOK x → ∃ y,Apply v x y ∧ B.sourceOK y
def witnessedArrowTarget (A B : WitnessDatum) (v : Value) : Prop :=
  ∀ x,A.targetOK x → ∃ y,Apply v x y ∧ B.targetOK y
def witnessedArrowRel (A B : WitnessDatum) (f p : Value) (w : Nat) : Prop :=
  witnessedArrowSource A B f ∧ witnessedArrowTarget A B p ∧
  ∀ x y u,A.rel x y u → ∃ a b v,Apply f x a ∧ Apply p y b ∧ v∈evalIndex w u ∧ B.rel a b v

theorem witnessedPointwiseTarget {A B : WitnessDatum} {p q : Value}
    (hp : witnessedArrowTarget A B p) (hq : witnessedArrowTarget A B q) :
    witnessedArrowTarget A B (pointwiseResult B.dict p q) := by
  intro x hx
  obtain ⟨a,ha,oka⟩ := hp x hx
  obtain ⟨b,hb,okb⟩ := hq x hx
  obtain ⟨f,r,h₁,h₂,okr⟩ := B.joinTotal oka okb
  exact ⟨r,pointwiseApply ha hb h₁ h₂,okr⟩

theorem witnessedPointwiseLeft {A B : WitnessDatum} {v p q : Value} {w : Nat}
    (hp : witnessedArrowRel A B v p w) (hq : witnessedArrowTarget A B q) :
    witnessedArrowRel A B v (pointwiseResult B.dict p q) (Encodable.encode (Nat.Partrec.Code.comp B.leftWitness (ofNat RCode w))) := by
  refine ⟨hp.1,witnessedPointwiseTarget hp.2.1 hq,?_⟩
  intro x y u hxy
  obtain ⟨a,b,z,ha,hb,hz,hrel⟩ := hp.2.2 x y u hxy
  obtain ⟨c,hc,okc⟩ := hq y (A.target_of_rel hxy)
  obtain ⟨f,r,h₁,h₂,okr⟩ := B.joinTotal (B.target_of_rel hrel) okc
  obtain ⟨z',hz',hrel'⟩ := B.joinLeft hrel okc h₁ h₂
  refine ⟨a,r,z',ha,pointwiseApply hb hc h₁ h₂,?_,hrel'⟩
  rw [evalIndexCode]
  exact Part.mem_bind hz hz'

theorem witnessedPointwiseRight {A B : WitnessDatum} {v p q : Value} {w : Nat}
    (hp : witnessedArrowTarget A B p) (hq : witnessedArrowRel A B v q w) :
    witnessedArrowRel A B v (pointwiseResult B.dict p q) (Encodable.encode (Nat.Partrec.Code.comp B.rightWitness (ofNat RCode w))) := by
  refine ⟨hq.1,witnessedPointwiseTarget hp hq.2.1,?_⟩
  intro x y u hxy
  obtain ⟨a,c,z,ha,hc,hz,hrel⟩ := hq.2.2 x y u hxy
  obtain ⟨b,hb,okb⟩ := hp y (A.target_of_rel hxy)
  obtain ⟨f,r,h₁,h₂,okr⟩ := B.joinTotal okb (B.target_of_rel hrel)
  obtain ⟨z',hz',hrel'⟩ := B.joinRight okb hrel h₁ h₂
  refine ⟨a,r,z',ha,pointwiseApply hb hc h₁ h₂,?_,hrel'⟩
  rw [evalIndexCode]
  exact Part.mem_bind hz hz'

/-- The same actual pointwise dictionary as the host semantics, now
with recursively transformed witness codes at every arrow type. -/
def effectiveArrow (A B : WitnessDatum) : WitnessDatum where
  sourceOK := witnessedArrowSource A B
  targetOK := witnessedArrowTarget A B
  rel := witnessedArrowRel A B
  dict := pointwiseDict B.dict
  leftWitness := composeWitnessCode B.leftWitness
  rightWitness := composeWitnessCode B.rightWitness
  source_of_rel h := h.1
  target_of_rel h := h.2.1
  joinTotal hp hq := ⟨_,_,pointwiseFirstRun _ _,pointwiseSecondRun _ _ _,witnessedPointwiseTarget hp hq⟩
  joinLeft := by
    intro a p q f r w hp hq h₁ h₂
    have e := Run.unique h₁ (pointwiseFirstRun _ _)
    subst f
    have e := Run.unique h₂ (pointwiseSecondRun _ _ _)
    subst r
    exact ⟨_,by rw [composeWitnessCodeEval];exact Part.mem_some _,witnessedPointwiseLeft hp hq⟩
  joinRight := by
    intro a p q f r w hp hq h₁ h₂
    have e := Run.unique h₁ (pointwiseFirstRun _ _)
    subst f
    have e := Run.unique h₂ (pointwiseSecondRun _ _ _)
    subst r
    exact ⟨_,by rw [composeWitnessCodeEval];exact Part.mem_some _,witnessedPointwiseRight hp hq⟩

#print axioms composeWitnessCodePrim
#print axioms effectiveGround
#print axioms effectiveArrow
end NativeLongAsk.OrderSemantic
