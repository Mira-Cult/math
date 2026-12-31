import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.ActualArrowWitness
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.UniversalWitnessCode
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk Denumerable Encodable

section Universal
variable {D : Type} (admit : D → Prop) (payload : D → Value)
variable (payloadWitness : D → Nat) (body : D → WitnessDatum)

def witnessedUniversalSource (f : Value) : Prop :=
  ∀ x,admit x  →  ∃ a,Specialize f a ∧ (body x).sourceOK a

def witnessedUniversalTarget (p : Value) : Prop :=
  ∀ x,admit x  →  ∃ a b,Specialize p a ∧ Apply a (payload x) b ∧ (body x).targetOK b

def witnessedUniversalRel (f p : Value) (w : Nat) : Prop :=
  witnessedUniversalSource admit body f ∧ witnessedUniversalTarget admit payload body p ∧
  ∀ x,admit x  →  ∃ a b c z,Specialize f a ∧ Specialize p b ∧ Apply b (payload x) c ∧
    z∈evalIndex w (payloadWitness x) ∧ (body x).rel a c z

def ActualWitnessProducer (b : Ty) (e : List Value) : Prop :=
  ∀ x,admit x  →  Eval (OrderPotential.joinTerm b) (payload x::e) (body x).dict

/-- The one recursive generator returns the exact pair of join
witness transforms for every admitted branch, not a nonuniform
existence assertion for individually chosen indices. -/
def DictionaryWitnessProducer (J : Nat) : Prop :=
  ∀ x,admit x  → 
    Nat.pair (Encodable.encode (body x).leftWitness) (Encodable.encode (body x).rightWitness)
      ∈ evalIndex J (payloadWitness x)

variable (stable : ∀ x,admit x → WitnessStable (body x))

include stable in
theorem witnessedActualUniversalLeft {b : Ty} {e : List Value} {x : D} (hx : admit x)
    (hd : ActualWitnessProducer admit payload body b e) {p q ps qs v a c : Value} {w : Nat}
    (hp : Specialize p ps) (ha : Apply ps (payload x) a)
    (hq : Specialize q qs) (hc : Apply qs (payload x) c)
    (oka : (body x).rel v a w) (okc : (body x).targetOK c) :
    ∃ r z,Apply (actualUniversalSpec b e p q) (payload x) r ∧ z∈(body x).leftWitness.eval w ∧ (body x).rel v r z := by
  obtain ⟨d,hd',rd⟩ := (hd x hx).forward (.eval (.ren _ _) (shiftedBinder e (payload x) q p))
  obtain ⟨f,r,hf,hr,ok⟩ := joinRenamed (stable x hx).forget rd ((body x).target_of_rel oka) okc
  obtain ⟨z,hz,hr'⟩ := witnessedJoinRenamedLeft (stable x hx) rd oka okc hf hr
  exact ⟨r,z,.closure (.app (.app hd' (.app (.spec (.var rfl) hp) (.var rfl) ha) hf)
    (.app (.spec (.var rfl) hq) (.var rfl) hc) hr),hz,hr'⟩

include stable in
theorem witnessedActualUniversalRight {b : Ty} {e : List Value} {x : D} (hx : admit x)
    (hd : ActualWitnessProducer admit payload body b e) {p q ps qs v a c : Value} {w : Nat}
    (hp : Specialize p ps) (ha : Apply ps (payload x) a)
    (hq : Specialize q qs) (hc : Apply qs (payload x) c)
    (oka : (body x).targetOK a) (okc : (body x).rel v c w) :
    ∃ r z,Apply (actualUniversalSpec b e p q) (payload x) r ∧ z∈(body x).rightWitness.eval w ∧ (body x).rel v r z := by
  obtain ⟨d,hd',rd⟩ := (hd x hx).forward (.eval (.ren _ _) (shiftedBinder e (payload x) q p))
  obtain ⟨f,r,hf,hr,ok⟩ := joinRenamed (stable x hx).forget rd oka ((body x).target_of_rel okc)
  obtain ⟨z,hz,hr'⟩ := witnessedJoinRenamedRight (stable x hx) rd oka okc hf hr
  exact ⟨r,z,.closure (.app (.app hd' (.app (.spec (.var rfl) hp) (.var rfl) ha) hf)
    (.app (.spec (.var rfl) hq) (.var rfl) hc) hr),hz,hr'⟩

include stable in
theorem witnessedActualUniversalTarget {k : Kind} {b : Ty} {e : List Value}
    (hd : ActualWitnessProducer admit payload body b e) {p q : Value}
    (hp : witnessedUniversalTarget admit payload body p) (hq : witnessedUniversalTarget admit payload body q) :
    witnessedUniversalTarget admit payload body (actualUniversalResult k b e p q) :=
  actualUniversalTarget admit payload (fun x=>(body x).forget) (fun x hx=>(stable x hx).forget) hd hp hq

include stable in
theorem witnessedActualUniversalJoinLeft {k : Kind} {b : Ty} {e : List Value} {J w : Nat}
    (hd : ActualWitnessProducer admit payload body b e)
    (hJ : DictionaryWitnessProducer admit payloadWitness body J) {v p q : Value}
    (hp : witnessedUniversalRel admit payload payloadWitness body v p w)
    (hq : witnessedUniversalTarget admit payload body q) :
    witnessedUniversalRel admit payload payloadWitness body v (actualUniversalResult k b e p q)
      (Encodable.encode (universalWitnessValueCode false J w)) := by
  refine ⟨hp.1,witnessedActualUniversalTarget admit payload body stable hd hp.2.1 hq,?_⟩
  intro x hx
  obtain ⟨a,ps,b',z,ha,hs,hb,hz,hr⟩ := hp.2.2 x hx
  obtain ⟨qs,c,ht,hc,okc⟩ := hq x hx
  obtain ⟨r,z',hr',hz',he⟩ := witnessedActualUniversalLeft admit payload body stable hx hd hs hb ht hc hr okc
  exact ⟨a,_,r,z',ha,actualUniversalSpecRun _ _ _ _ _,hr',universalWitnessLeftRun (hJ x hx) hz hz',he⟩

include stable in
theorem witnessedActualUniversalJoinRight {k : Kind} {b : Ty} {e : List Value} {J w : Nat}
    (hd : ActualWitnessProducer admit payload body b e)
    (hJ : DictionaryWitnessProducer admit payloadWitness body J) {v p q : Value}
    (hp : witnessedUniversalTarget admit payload body p)
    (hq : witnessedUniversalRel admit payload payloadWitness body v q w) :
    witnessedUniversalRel admit payload payloadWitness body v (actualUniversalResult k b e p q)
      (Encodable.encode (universalWitnessValueCode true J w)) := by
  refine ⟨hq.1,witnessedActualUniversalTarget admit payload body stable hd hp hq.2.1,?_⟩
  intro x hx
  obtain ⟨a,qs,c,z,ha,ht,hc,hz,hr⟩ := hq.2.2 x hx
  obtain ⟨ps,b',hs,hb,okb⟩ := hp x hx
  obtain ⟨r,z',hr',hz',he⟩ := witnessedActualUniversalRight admit payload body stable hx hd hs hb ht hc okb hr
  exact ⟨a,_,r,z',ha,actualUniversalSpecRun _ _ _ _ _,hr',universalWitnessRightRun (hJ x hx) hz hz',he⟩

include stable in
/-- Proper universal dictionary on an arbitrary admitted data type.
The original impredicative actual term is unchanged, and its witness
argument is supplied by one uniformly recursive dictionary producer. -/
noncomputable def effectiveActualUniversal (k : Kind) (b : Ty) (e : List Value) (J : Nat)
    (hd : ActualWitnessProducer admit payload body b e)
    (hJ : DictionaryWitnessProducer admit payloadWitness body J) : WitnessDatum where
  sourceOK := witnessedUniversalSource admit body
  targetOK := witnessedUniversalTarget admit payload body
  rel := witnessedUniversalRel admit payload payloadWitness body
  dict := actualUniversalDictionary k b e
  leftWitness := universalWitnessCode false J
  rightWitness := universalWitnessCode true J
  source_of_rel h := h.1
  target_of_rel h := h.2.1
  joinTotal hp hq := ⟨_,_,actualUniversalFirstRun _ _ _ _,actualUniversalSecondRun _ _ _ _ _,
    witnessedActualUniversalTarget admit payload body stable hd hp hq⟩
  joinLeft := by
    intro a p q f r w hp hq hf hr
    have x := Run.unique hf (actualUniversalFirstRun k b e _)
    subst f
    have x := Run.unique hr (actualUniversalSecondRun k b e _ _)
    subst r
    exact ⟨_,by rw [universalWitnessCodeEval];exact Part.mem_some _,
      witnessedActualUniversalJoinLeft admit payload payloadWitness body stable hd hJ hp hq⟩
  joinRight := by
    intro a p q f r w hp hq hf hr
    have x := Run.unique hf (actualUniversalFirstRun k b e _)
    subst f
    have x := Run.unique hr (actualUniversalSecondRun k b e _ _)
    subst r
    exact ⟨_,by rw [universalWitnessCodeEval];exact Part.mem_some _,
      witnessedActualUniversalJoinRight admit payload payloadWitness body stable hd hJ hp hq⟩

include stable in
theorem witnessedUniversalSourceStable {f g : Value} (r : RenVal f g) :
    witnessedUniversalSource admit body f↔witnessedUniversalSource admit body g :=
  universalSourceStable (body:=fun x=>(body x).forget) (fun x hx=>(stable x hx).forget) r

include stable in
theorem witnessedUniversalTargetStable {f g : Value} (r : RenVal f g) :
    witnessedUniversalTarget admit payload body f↔witnessedUniversalTarget admit payload body g :=
  universalTargetStable (body:=fun x=>(body x).forget) (fun x hx=>(stable x hx).forget) r

include stable in
theorem witnessedUniversalRelStable {a b p q : Value} {w : Nat} (ra : RenVal a b) (rp : RenVal p q) :
    witnessedUniversalRel admit payload payloadWitness body a p w↔witnessedUniversalRel admit payload payloadWitness body b q w := by
  constructor
  · intro h
    refine ⟨(witnessedUniversalSourceStable admit body stable ra).mp h.1,
      (witnessedUniversalTargetStable admit payload body stable rp).mp h.2.1,?_⟩
    intro x hx
    obtain ⟨c,d,e,z,hc,hd,he,hz,hr⟩ := h.2.2 x hx
    obtain ⟨c',hc',rc⟩ := hc.forward (.spec ra)
    obtain ⟨d',hd',rd⟩ := hd.forward (.spec rp)
    obtain ⟨e',he',re⟩ := he.forward (.app rd (.refl _))
    exact ⟨c',d',e',z,hc',hd',he',hz,((stable x hx).rel rc re).mp hr⟩
  · intro h
    refine ⟨(witnessedUniversalSourceStable admit body stable ra).mpr h.1,
      (witnessedUniversalTargetStable admit payload body stable rp).mpr h.2.1,?_⟩
    intro x hx
    obtain ⟨c,d,e,z,hc,hd,he,hz,hr⟩ := h.2.2 x hx
    obtain ⟨c',hc',rc⟩ := hc.backward (.spec ra)
    obtain ⟨d',hd',rd⟩ := hd.backward (.spec rp)
    obtain ⟨e',he',re⟩ := he.backward (.app rd (.refl _))
    exact ⟨c',d',e',z,hc',hd',he',hz,((stable x hx).rel rc re).mpr hr⟩

include stable in
theorem effectiveActualUniversalStable (k : Kind) (b : Ty) (e : List Value) (J : Nat)
    (hd : ActualWitnessProducer admit payload body b e)
    (hJ : DictionaryWitnessProducer admit payloadWitness body J) :
    WitnessStable (effectiveActualUniversal admit payload payloadWitness body stable k b e J hd hJ) :=
  ⟨witnessedUniversalSourceStable admit body stable,witnessedUniversalTargetStable admit payload body stable,
    witnessedUniversalRelStable admit payload payloadWitness body stable⟩
end Universal

#print axioms effectiveActualUniversal
#print axioms effectiveActualUniversalStable
end NativeLongAsk.OrderSemantic