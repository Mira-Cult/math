import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.WitnessDatum
import OrdinalAnalysisAdaptersAggregate436.ActualDictionary
import OrdinalAnalysisAdaptersAggregate436.ValueEquiv
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk Denumerable Encodable

/-- Every effective address witness is unchanged by any exact equality
of the admitted address domains; the numerical algorithm itself is
unchanged. -/
theorem EffectiveAddressEmbedding.domainCongr {a a' b b' : Value} {c : RCode}
    (ha : ∀ x,Admits a x↔Admits a' x) (hb : ∀ x,Admits b x↔Admits b' x) :
    EffectiveAddressEmbedding a b c ↔ EffectiveAddressEmbedding a' b' c := by
  constructor
  · intro h
    constructor
    · intro x hx
      obtain ⟨y,hy,e⟩ := h.total x ((ha x).mpr hx)
      exact ⟨y,(hb y).mp hy,e⟩
    · intro x x' y y' hx hx' hy hy' e e'
      exact h.exact _ _ _ _ ((ha _).mpr hx) ((ha _).mpr hx') ((hb _).mpr hy) ((hb _).mpr hy') e e'
    · intro x x' y y' hx hx' hy hy' e e' he
      exact h.injective _ _ _ _ ((ha _).mpr hx) ((ha _).mpr hx') ((hb _).mpr hy) ((hb _).mpr hy') e e' he
  · intro h
    constructor
    · intro x hx
      obtain ⟨y,hy,e⟩ := h.total x ((ha x).mp hx)
      exact ⟨y,(hb y).mpr hy,e⟩
    · intro x x' y y' hx hx' hy hy' e e'
      exact h.exact _ _ _ _ ((ha _).mp hx) ((ha _).mp hx') ((hb _).mp hy) ((hb _).mp hy') e e'
    · intro x x' y y' hx hx' hy hy' e e' he
      exact h.injective _ _ _ _ ((ha _).mp hx) ((ha _).mp hx') ((hb _).mp hy) ((hb _).mp hy') e e' he

structure WitnessStable (A : WitnessDatum) : Prop where
  source : ∀ {a b}, RenVal a b → (A.sourceOK a↔A.sourceOK b)
  target : ∀ {p q}, RenVal p q → (A.targetOK p↔A.targetOK q)
  rel : ∀ {a b p q w}, RenVal a b → RenVal p q → (A.rel a p w↔A.rel b q w)

def WitnessDatum.forget (A : WitnessDatum) : ProperDatum where
  sourceOK := A.sourceOK
  targetOK := A.targetOK
  rel a b := ∃ w,A.rel a b w
  dict := A.dict
  source_of_rel := by rintro _ _ ⟨w,h⟩;exact A.source_of_rel h
  target_of_rel := by rintro _ _ ⟨w,h⟩;exact A.target_of_rel h
  joinTotal := A.joinTotal
  joinLeft := by
    rintro a p q f r ⟨w,h⟩ hq hf hr
    obtain ⟨u,hu,hu'⟩ := A.joinLeft h hq hf hr
    exact ⟨u,hu'⟩
  joinRight := by
    rintro a p q f r hp ⟨w,h⟩ hf hr
    obtain ⟨u,hu,hu'⟩ := A.joinRight hp h hf hr
    exact ⟨u,hu'⟩

theorem WitnessStable.forget {A : WitnessDatum} (s : WitnessStable A) : Stable A.forget := by
  constructor
  · exact s.source
  · exact s.target
  · intro a b p q ra rp
    exact ⟨fun ⟨w,h⟩=>⟨w,(s.rel ra rp).mp h⟩,fun ⟨w,h⟩=>⟨w,(s.rel ra rp).mpr h⟩⟩

theorem effectiveGroundStable : WitnessStable effectiveGround := by
  constructor
  · exact groundStable.source
  · exact groundStable.target
  · intro a b p q w ra rp
    have ha : ∀ x,Admits a x↔Admits b x := fun _=>⟨fun h=>h.forward ra,fun h=>h.backward ra⟩
    have hp : ∀ x,Admits p x↔Admits q x := fun _=>⟨fun h=>h.forward rp,fun h=>h.backward rp⟩
    have h := EffectiveAddressEmbedding.domainCongr (c:=ofNat RCode w) ha hp
    change effectiveGroundRel a p w↔effectiveGroundRel b q w
    exact and_congr (groundStable.source ra) (and_congr (groundStable.target rp) h)

theorem witnessedArrowSourceStable {A B : WitnessDatum} (s : WitnessStable B) {f g : Value}
    (r : RenVal f g) : witnessedArrowSource A B f↔witnessedArrowSource A B g :=
  arrowSourceStable (A:=A.forget) s.forget r

theorem witnessedArrowTargetStable {A B : WitnessDatum} (s : WitnessStable B) {f g : Value}
    (r : RenVal f g) : witnessedArrowTarget A B f↔witnessedArrowTarget A B g :=
  arrowTargetStable (A:=A.forget) s.forget r

theorem effectiveArrowStable {A B : WitnessDatum} (s : WitnessStable B) : WitnessStable (effectiveArrow A B) := by
  constructor
  · exact witnessedArrowSourceStable s
  · exact witnessedArrowTargetStable s
  · intro a b p q w ra rp
    constructor
    · intro h
      refine ⟨(witnessedArrowSourceStable s ra).mp h.1,(witnessedArrowTargetStable s rp).mp h.2.1,?_⟩
      intro x y u hr
      obtain ⟨c,d,v,hc,hd,he,hr'⟩ := h.2.2 x y u hr
      obtain ⟨c',hc',rc⟩ := hc.forward (.app ra (.refl _))
      obtain ⟨d',hd',rd⟩ := hd.forward (.app rp (.refl _))
      exact ⟨c',d',v,hc',hd',he,(s.rel rc rd).mp hr'⟩
    · intro h
      refine ⟨(witnessedArrowSourceStable s ra).mpr h.1,(witnessedArrowTargetStable s rp).mpr h.2.1,?_⟩
      intro x y u hr
      obtain ⟨c,d,v,hc,hd,he,hr'⟩ := h.2.2 x y u hr
      obtain ⟨c',hc',rc⟩ := hc.backward (.app ra (.refl _))
      obtain ⟨d',hd',rd⟩ := hd.backward (.app rp (.refl _))
      exact ⟨c',d',v,hc',hd',he,(s.rel rc rd).mpr hr'⟩

theorem witnessedJoinRenamedLeft {A : WitnessDatum} (s : WitnessStable A) {d : Value} (hd : RenVal A.dict d)
    {a p q f r : Value} {w : Nat} (hp : A.rel a p w) (hq : A.targetOK q)
    (hf : Apply d p f) (hr : Apply f q r) :
    ∃ w',w'∈A.leftWitness.eval w ∧ A.rel a r w' := by
  obtain ⟨f',hf',rf⟩ := hf.backward (.app hd (.refl _))
  obtain ⟨r',hr',rr⟩ := hr.backward (.app rf (.refl _))
  obtain ⟨w',hw,hw'⟩ := A.joinLeft hp hq hf' hr'
  exact ⟨w',hw,(s.rel (.refl _) rr).mp hw'⟩

theorem witnessedJoinRenamedRight {A : WitnessDatum} (s : WitnessStable A) {d : Value} (hd : RenVal A.dict d)
    {a p q f r : Value} {w : Nat} (hp : A.targetOK p) (hq : A.rel a q w)
    (hf : Apply d p f) (hr : Apply f q r) :
    ∃ w',w'∈A.rightWitness.eval w ∧ A.rel a r w' := by
  obtain ⟨f',hf',rf⟩ := hf.backward (.app hd (.refl _))
  obtain ⟨r',hr',rr⟩ := hr.backward (.app rf (.refl _))
  obtain ⟨w',hw,hw'⟩ := A.joinRight hp hq hf' hr'
  exact ⟨w',hw,(s.rel (.refl _) rr).mp hw'⟩

#print axioms effectiveGroundStable
#print axioms effectiveArrowStable
#print axioms witnessedJoinRenamedLeft
end NativeLongAsk.OrderSemantic