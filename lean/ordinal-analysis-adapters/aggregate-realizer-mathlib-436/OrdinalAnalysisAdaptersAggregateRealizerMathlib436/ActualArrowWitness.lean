import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.WitnessStability
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk Denumerable Encodable

theorem witnessedActualArrowResultLeft {B : WitnessDatum} (s : WitnessStable B) {b : Ty} {e : List Value}
    (hd : Eval (OrderPotential.joinTerm b) e B.dict) {p q x v a c : Value} {w : Nat}
    (hp : Apply p x a) (hq : Apply q x c) (ha : B.rel v a w) (hc : B.targetOK c) :
    ∃ r z,Apply (actualArrowResult b e p q) x r ∧ z∈B.leftWitness.eval w ∧ B.rel v r z := by
  obtain ⟨d,hd',rd⟩ := hd.forward (.eval (.ren _ _) (shiftedThree e x q p))
  obtain ⟨f,r,hf,hr,ok⟩ := joinRenamed s.forget rd (B.target_of_rel ha) hc
  obtain ⟨z,hz,hr'⟩ := witnessedJoinRenamedLeft s rd ha hc hf hr
  exact ⟨r,z,.closure (.app (.app hd' (.app (.var rfl) (.var rfl) hp) hf)
    (.app (.var rfl) (.var rfl) hq) hr),hz,hr'⟩

theorem witnessedActualArrowResultRight {B : WitnessDatum} (s : WitnessStable B) {b : Ty} {e : List Value}
    (hd : Eval (OrderPotential.joinTerm b) e B.dict) {p q x v a c : Value} {w : Nat}
    (hp : Apply p x a) (hq : Apply q x c) (ha : B.targetOK a) (hc : B.rel v c w) :
    ∃ r z,Apply (actualArrowResult b e p q) x r ∧ z∈B.rightWitness.eval w ∧ B.rel v r z := by
  obtain ⟨d,hd',rd⟩ := hd.forward (.eval (.ren _ _) (shiftedThree e x q p))
  obtain ⟨f,r,hf,hr,ok⟩ := joinRenamed s.forget rd ha (B.target_of_rel hc)
  obtain ⟨z,hz,hr'⟩ := witnessedJoinRenamedRight s rd ha hc hf hr
  exact ⟨r,z,.closure (.app (.app hd' (.app (.var rfl) (.var rfl) hp) hf)
    (.app (.var rfl) (.var rfl) hq) hr),hz,hr'⟩

theorem witnessedActualArrowTarget {A B : WitnessDatum} (s : WitnessStable B) {b : Ty} {e : List Value}
    (hd : Eval (OrderPotential.joinTerm b) e B.dict) {p q : Value}
    (hp : witnessedArrowTarget A B p) (hq : witnessedArrowTarget A B q) :
    witnessedArrowTarget A B (actualArrowResult b e p q) :=
  actualArrowTarget (A:=A.forget) (B:=B.forget) s.forget hd hp hq

theorem witnessedActualArrowLeft {A B : WitnessDatum} (s : WitnessStable B) {b : Ty} {e : List Value}
    (hd : Eval (OrderPotential.joinTerm b) e B.dict) {v p q : Value} {w : Nat}
    (hp : witnessedArrowRel A B v p w) (hq : witnessedArrowTarget A B q) :
    witnessedArrowRel A B v (actualArrowResult b e p q)
      (Encodable.encode (Nat.Partrec.Code.comp B.leftWitness (ofNat RCode w))) := by
  refine ⟨hp.1,witnessedActualArrowTarget s hd hp.2.1 hq,?_⟩
  intro x y u hxy
  obtain ⟨a,b',z,ha,hb,hz,hrel⟩ := hp.2.2 x y u hxy
  obtain ⟨c,hc,okc⟩ := hq y (A.target_of_rel hxy)
  obtain ⟨r,z',hr,hz',hrel'⟩ := witnessedActualArrowResultLeft s hd hb hc hrel okc
  refine ⟨a,r,z',ha,hr,?_,hrel'⟩
  rw [evalIndexCode]
  exact Part.mem_bind hz hz'

theorem witnessedActualArrowRight {A B : WitnessDatum} (s : WitnessStable B) {b : Ty} {e : List Value}
    (hd : Eval (OrderPotential.joinTerm b) e B.dict) {v p q : Value} {w : Nat}
    (hp : witnessedArrowTarget A B p) (hq : witnessedArrowRel A B v q w) :
    witnessedArrowRel A B v (actualArrowResult b e p q)
      (Encodable.encode (Nat.Partrec.Code.comp B.rightWitness (ofNat RCode w))) := by
  refine ⟨hq.1,witnessedActualArrowTarget s hd hp hq.2.1,?_⟩
  intro x y u hxy
  obtain ⟨a,c,z,ha,hc,hz,hrel⟩ := hq.2.2 x y u hxy
  obtain ⟨b',hb,okb⟩ := hp y (A.target_of_rel hxy)
  obtain ⟨r,z',hr,hz',hrel'⟩ := witnessedActualArrowResultRight s hd hb hc okb hrel
  refine ⟨a,r,z',ha,hr,?_,hrel'⟩
  rw [evalIndexCode]
  exact Part.mem_bind hz hz'

/-- The witness relation for the actual compiled arrow dictionary,
including re-evaluation in its extended closure environment. -/
noncomputable def effectiveActualArrow (A B : WitnessDatum) (s : WitnessStable B) (a b : Ty) (e : List Value)
    (hd : Eval (OrderPotential.joinTerm b) e B.dict) : WitnessDatum where
  sourceOK := witnessedArrowSource A B
  targetOK := witnessedArrowTarget A B
  rel := witnessedArrowRel A B
  dict := actualArrowDictionary a b e
  leftWitness := composeWitnessCode B.leftWitness
  rightWitness := composeWitnessCode B.rightWitness
  source_of_rel h := h.1
  target_of_rel h := h.2.1
  joinTotal hp hq := ⟨_,_,actualArrowFirstRun _ _ _ _,actualArrowSecondRun _ _ _ _ _,
    witnessedActualArrowTarget s hd hp hq⟩
  joinLeft := by
    intro a' p q f r w hp hq h₁ h₂
    have e₁ := Run.unique h₁ (actualArrowFirstRun _ _ _ _)
    subst f
    have e₂ := Run.unique h₂ (actualArrowSecondRun _ _ _ _ _)
    subst r
    exact ⟨_,by rw [composeWitnessCodeEval];exact Part.mem_some _,witnessedActualArrowLeft s hd hp hq⟩
  joinRight := by
    intro a' p q f r w hp hq h₁ h₂
    have e₁ := Run.unique h₁ (actualArrowFirstRun _ _ _ _)
    subst f
    have e₂ := Run.unique h₂ (actualArrowSecondRun _ _ _ _ _)
    subst r
    exact ⟨_,by rw [composeWitnessCodeEval];exact Part.mem_some _,witnessedActualArrowRight s hd hp hq⟩

theorem effectiveActualArrowStable {A B : WitnessDatum} (s : WitnessStable B) (a b : Ty) (e : List Value)
    (hd : Eval (OrderPotential.joinTerm b) e B.dict) : WitnessStable (effectiveActualArrow A B s a b e hd) :=
  ⟨(effectiveArrowStable (A:=A) s).source,(effectiveArrowStable (A:=A) s).target,(effectiveArrowStable (A:=A) s).rel⟩

#print axioms effectiveActualArrow
#print axioms effectiveActualArrowStable
end NativeLongAsk.OrderSemantic