import OrdinalAnalysisAdaptersAggregate436.Stability
import OrderPotentialTerms
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis OrderPotential

theorem shiftedThree (e : List Value) (a b c : Value) :
    EnvMatch (·+3) e (a::b::c::e) := by
  constructor
  · intro i; simp
  · intro i v h
    exact ⟨v,by simpa [Nat.add_comm,List.getElem?_cons] using h,.refl _⟩

theorem shiftedBinder (e : List Value) (d p q : Value) :
    EnvMatch (fun | 0=>0 | i+1=>i+3) (d::e) (d::p::q::e) := by
  constructor
  · intro i; cases i with
    | zero => simp
    | succ i => simp
  · intro i v h
    cases i with
    | zero => simp at h; subst v; exact ⟨d,rfl,.refl _⟩
    | succ i => exact ⟨v,by simpa [Nat.add_comm,List.getElem?_cons] using h,.refl _⟩

/-- Joining with any extensionally relabelled implementation of a stable
dictionary maintains its actual contract. -/
theorem joinRenamed {A : ProperDatum} (s : Stable A) {d : Value}
    (hd : RenVal A.dict d) : ∀ {p q}, A.targetOK p → A.targetOK q →
    ∃ f r, Apply d p f ∧ Apply f q r ∧ A.targetOK r := by
  intro p q hp hq
  obtain ⟨f,r,hf,hr,ok⟩ := A.joinTotal hp hq
  obtain ⟨f',hf',rf⟩ := hf.forward (.app hd (.refl _))
  obtain ⟨r',hr',rr⟩ := hr.forward (.app rf (.refl _))
  exact ⟨f',r',hf',hr',(s.target rr).mp ok⟩

theorem joinRenamedLeft {A : ProperDatum} (s : Stable A) {d : Value}
    (hd : RenVal A.dict d) {a p q f r : Value} (hp : A.rel a p) (hq : A.targetOK q)
    (hf : Apply d p f) (hr : Apply f q r) : A.rel a r := by
  obtain ⟨f',hf',rf⟩ := hf.backward (.app hd (.refl _))
  obtain ⟨r',hr',rr⟩ := hr.backward (.app rf (.refl _))
  exact (s.rel (.refl _) rr).mp (A.joinLeft hp hq hf' hr')

theorem joinRenamedRight {A : ProperDatum} (s : Stable A) {d : Value}
    (hd : RenVal A.dict d) {a p q f r : Value} (hp : A.targetOK p) (hq : A.rel a q)
    (hf : Apply d p f) (hr : Apply f q r) : A.rel a r := by
  obtain ⟨f',hf',rf⟩ := hf.backward (.app hd (.refl _))
  obtain ⟨r',hr',rr⟩ := hr.backward (.app rf (.refl _))
  exact (s.rel (.refl _) rr).mp (A.joinRight hp hq hf' hr')

/-- The actual source dictionary may use freshly evaluated dictionaries
inside arrow and universal closures. This is their executable body,
not a replacement dictionary oracle. -/
def actualArrowBody (b : Ty) : Term :=
  .app (.app ((joinTerm b).ren (·+3)) (.app (.var 2) (.var 0))) (.app (.var 1) (.var 0))

def actualArrowResult (b : Ty) (e : List Value) (p q : Value) : Value :=
  .closure (actualArrowBody b) (q::p::e)

theorem actualArrowResultApply {B : ProperDatum} (s : Stable B) {b : Ty} {e : List Value}
    (hd : Eval (joinTerm b) e B.dict) {p q x a c : Value}
    (hp : Apply p x a) (hq : Apply q x c) (ha : B.targetOK a) (hc : B.targetOK c) :
    ∃ r, Apply (actualArrowResult b e p q) x r ∧ B.targetOK r := by
  obtain ⟨d,hd',rd⟩ := hd.forward (.eval (.ren _ _) (shiftedThree e x q p))
  obtain ⟨f,r,hf,hr,ok⟩ := joinRenamed s rd ha hc
  exact ⟨r,.closure (.app (.app hd' (.app (.var rfl) (.var rfl) hp) hf)
    (.app (.var rfl) (.var rfl) hq) hr),ok⟩

theorem actualArrowResultLeft {B : ProperDatum} (s : Stable B) {b : Ty} {e : List Value}
    (hd : Eval (joinTerm b) e B.dict) {p q x v a c : Value}
    (hp : Apply p x a) (hq : Apply q x c) (ha : B.rel v a) (hc : B.targetOK c) :
    ∃ r, Apply (actualArrowResult b e p q) x r ∧ B.rel v r := by
  obtain ⟨d,hd',rd⟩ := hd.forward (.eval (.ren _ _) (shiftedThree e x q p))
  obtain ⟨f,r,hf,hr,ok⟩ := joinRenamed s rd (B.target_of_rel ha) hc
  exact ⟨r,.closure (.app (.app hd' (.app (.var rfl) (.var rfl) hp) hf)
    (.app (.var rfl) (.var rfl) hq) hr),joinRenamedLeft s rd ha hc hf hr⟩

theorem actualArrowResultRight {B : ProperDatum} (s : Stable B) {b : Ty} {e : List Value}
    (hd : Eval (joinTerm b) e B.dict) {p q x v a c : Value}
    (hp : Apply p x a) (hq : Apply q x c) (ha : B.targetOK a) (hc : B.rel v c) :
    ∃ r, Apply (actualArrowResult b e p q) x r ∧ B.rel v r := by
  obtain ⟨d,hd',rd⟩ := hd.forward (.eval (.ren _ _) (shiftedThree e x q p))
  obtain ⟨f,r,hf,hr,ok⟩ := joinRenamed s rd ha (B.target_of_rel hc)
  exact ⟨r,.closure (.app (.app hd' (.app (.var rfl) (.var rfl) hp) hf)
    (.app (.var rfl) (.var rfl) hq) hr),joinRenamedRight s rd ha hc hf hr⟩

def actualArrowDictionary (a b : Ty) (e : List Value) : Value :=
  .closure (.lam (potential (.arr a b)) (.lam (potential a) (actualArrowBody b))) e

theorem actualArrowEval (a b : Ty) (e : List Value) :
    Eval (joinTerm (.arr a b)) e (actualArrowDictionary a b e) := .lam _ _ _

theorem actualArrowFirstRun (a b : Ty) (e : List Value) (p : Value) :
    Apply (actualArrowDictionary a b e) p
      (.closure (.lam (potential a) (actualArrowBody b)) (p::e)) := .closure (.lam _ _ _)

theorem actualArrowSecondRun (a b : Ty) (e : List Value) (p q : Value) :
    Apply (.closure (.lam (potential a) (actualArrowBody b)) (p::e)) q
      (actualArrowResult b e p q) := .closure (.lam _ _ _)

theorem actualArrowTarget {A B : ProperDatum} (s : Stable B) {b : Ty} {e : List Value}
    (hd : Eval (joinTerm b) e B.dict) {p q : Value}
    (hp : arrowTarget A B p) (hq : arrowTarget A B q) :
    arrowTarget A B (actualArrowResult b e p q) := by
  intro x hx
  obtain ⟨a,ha,oka⟩ := hp x hx
  obtain ⟨c,hc,okc⟩ := hq x hx
  exact actualArrowResultApply s hd ha hc oka okc

def actualArrow (A B : ProperDatum) (s : Stable B) (a b : Ty) (e : List Value)
    (hd : Eval (joinTerm b) e B.dict) : ProperDatum where
  sourceOK := arrowSource A B
  targetOK := arrowTarget A B
  rel := arrowRel A B
  dict := actualArrowDictionary a b e
  source_of_rel h := h.1
  target_of_rel h := h.2.1
  joinTotal hp hq := ⟨_,_,actualArrowFirstRun _ _ _ _,actualArrowSecondRun _ _ _ _ _,actualArrowTarget s hd hp hq⟩
  joinLeft hp hq hf hr := by
    have x := Run.unique hf (actualArrowFirstRun a b e _)
    subst_vars
    have x := Run.unique hr (actualArrowSecondRun a b e _ _)
    subst_vars
    refine ⟨hp.1,actualArrowTarget s hd hp.2.1 hq,?_⟩
    intro v w h
    obtain ⟨c,d,hc,hd',hcd⟩ := hp.2.2 v w h
    obtain ⟨f,hf,hf'⟩ := hq w (A.target_of_rel h)
    obtain ⟨r,hr,rr⟩ := actualArrowResultLeft s hd hd' hf hcd hf'
    exact ⟨c,r,hc,hr,rr⟩
  joinRight hp hq hf hr := by
    have x := Run.unique hf (actualArrowFirstRun a b e _)
    subst_vars
    have x := Run.unique hr (actualArrowSecondRun a b e _ _)
    subst_vars
    refine ⟨hq.1,actualArrowTarget s hd hp hq.2.1,?_⟩
    intro v w h
    obtain ⟨c,d,hc,hd',hcd⟩ := hq.2.2 v w h
    obtain ⟨f,hf,hf'⟩ := hp w (A.target_of_rel h)
    obtain ⟨r,hr,rr⟩ := actualArrowResultRight s hd hf hd' hf' hcd
    exact ⟨c,r,hc,hr,rr⟩

theorem actualArrowStable (A B : ProperDatum) (s : Stable B) (a b : Ty) (e : List Value)
    (hd : Eval (joinTerm b) e B.dict) : Stable (actualArrow A B s a b e hd) :=
  ⟨(arrowStable (A:=A) s).source,(arrowStable (A:=A) s).target,(arrowStable (A:=A) s).rel⟩

section ActualUniversal
variable {D : Type} (admit : D → Prop) (payload : D → Value)
variable (body : D → ProperDatum)
variable (stable : ∀ x, admit x → Stable (body x))

def actualUniversalBody (b : Ty) : Term :=
  .app (.app ((joinTerm b).ren (fun | 0=>0 | i+1=>i+3))
    (.app (.spec (.var 2) (.var 0)) (.var 0)))
    (.app (.spec (.var 1) (.var 0)) (.var 0))

def actualUniversalResult (k : Kind) (b : Ty) (e : List Value) (p q : Value) : Value :=
  .poly (.lam (dict k (.var 0)) (actualUniversalBody b)) (q::p::e)

def actualUniversalSpec (b : Ty) (e : List Value) (p q : Value) : Value :=
  .closure (actualUniversalBody b) (q::p::e)

theorem actualUniversalSpecRun (k : Kind) (b : Ty) (e : List Value) (p q : Value) :
    Specialize (actualUniversalResult k b e p q) (actualUniversalSpec b e p q) :=
  .poly (.lam _ _ _)

/-- Every admitted datum's dictionary is produced by actual syntax in
its extended environment; no external semantic predicate is queried. -/
def ActualProducer (b : Ty) (e : List Value) : Prop :=
  ∀ x, admit x → Eval (joinTerm b) (payload x :: e) (body x).dict

include stable in
theorem actualUniversalApply {b : Ty} {e : List Value} {x : D} (hx : admit x)
    (hd : ActualProducer admit payload body b e) {p q ps qs a c : Value}
    (hp : Specialize p ps) (ha : Apply ps (payload x) a)
    (hq : Specialize q qs) (hc : Apply qs (payload x) c)
    (oka : (body x).targetOK a) (okc : (body x).targetOK c) :
    ∃ r, Apply (actualUniversalSpec b e p q) (payload x) r ∧ (body x).targetOK r := by
  obtain ⟨d,hd',rd⟩ := (hd x hx).forward (.eval (.ren _ _) (shiftedBinder e (payload x) q p))
  obtain ⟨f,r,hf,hr,ok⟩ := joinRenamed (stable x hx) rd oka okc
  exact ⟨r,.closure (.app (.app hd' (.app (.spec (.var rfl) hp) (.var rfl) ha) hf)
    (.app (.spec (.var rfl) hq) (.var rfl) hc) hr),ok⟩

include stable in
theorem actualUniversalLeft {b : Ty} {e : List Value} {x : D} (hx : admit x)
    (hd : ActualProducer admit payload body b e) {p q ps qs v a c : Value}
    (hp : Specialize p ps) (ha : Apply ps (payload x) a)
    (hq : Specialize q qs) (hc : Apply qs (payload x) c)
    (oka : (body x).rel v a) (okc : (body x).targetOK c) :
    ∃ r, Apply (actualUniversalSpec b e p q) (payload x) r ∧ (body x).rel v r := by
  obtain ⟨d,hd',rd⟩ := (hd x hx).forward (.eval (.ren _ _) (shiftedBinder e (payload x) q p))
  obtain ⟨f,r,hf,hr,ok⟩ := joinRenamed (stable x hx) rd ((body x).target_of_rel oka) okc
  exact ⟨r,.closure (.app (.app hd' (.app (.spec (.var rfl) hp) (.var rfl) ha) hf)
    (.app (.spec (.var rfl) hq) (.var rfl) hc) hr),joinRenamedLeft (stable x hx) rd oka okc hf hr⟩

include stable in
theorem actualUniversalRight {b : Ty} {e : List Value} {x : D} (hx : admit x)
    (hd : ActualProducer admit payload body b e) {p q ps qs v a c : Value}
    (hp : Specialize p ps) (ha : Apply ps (payload x) a)
    (hq : Specialize q qs) (hc : Apply qs (payload x) c)
    (oka : (body x).targetOK a) (okc : (body x).rel v c) :
    ∃ r, Apply (actualUniversalSpec b e p q) (payload x) r ∧ (body x).rel v r := by
  obtain ⟨d,hd',rd⟩ := (hd x hx).forward (.eval (.ren _ _) (shiftedBinder e (payload x) q p))
  obtain ⟨f,r,hf,hr,ok⟩ := joinRenamed (stable x hx) rd oka ((body x).target_of_rel okc)
  exact ⟨r,.closure (.app (.app hd' (.app (.spec (.var rfl) hp) (.var rfl) ha) hf)
    (.app (.spec (.var rfl) hq) (.var rfl) hc) hr),joinRenamedRight (stable x hx) rd oka okc hf hr⟩

def actualUniversalDictionary (k : Kind) (b : Ty) (e : List Value) : Value :=
  .closure (.lam (potential (.all k b)) (.gen k (.lam (dict k (.var 0)) (actualUniversalBody b)))) e

theorem actualUniversalEval (k : Kind) (b : Ty) (e : List Value) :
    Eval (joinTerm (.all k b)) e (actualUniversalDictionary k b e) := .lam _ _ _

theorem actualUniversalFirstRun (k : Kind) (b : Ty) (e : List Value) (p : Value) :
    Apply (actualUniversalDictionary k b e) p
      (.closure (.gen k (.lam (dict k (.var 0)) (actualUniversalBody b))) (p::e)) :=
  .closure (.lam _ _ _)

theorem actualUniversalSecondRun (k : Kind) (b : Ty) (e : List Value) (p q : Value) :
    Apply (.closure (.gen k (.lam (dict k (.var 0)) (actualUniversalBody b))) (p::e)) q
      (actualUniversalResult k b e p q) := .closure (.gen _ _ _)

include stable in
theorem actualUniversalTarget {k : Kind} {b : Ty} {e : List Value}
    (hd : ActualProducer admit payload body b e) {p q : Value}
    (hp : universalTarget admit payload body p) (hq : universalTarget admit payload body q) :
    universalTarget admit payload body (actualUniversalResult k b e p q) := by
  intro x hx
  obtain ⟨ps,a,hs,ha,oka⟩ := hp x hx
  obtain ⟨qs,c,ht,hc,okc⟩ := hq x hx
  obtain ⟨r,hr,ok⟩ := actualUniversalApply admit payload body stable hx hd hs ha ht hc oka okc
  exact ⟨_,r,actualUniversalSpecRun _ _ _ _ _,hr,ok⟩

include stable in
def actualUniversal (k : Kind) (b : Ty) (e : List Value)
    (hd : ActualProducer admit payload body b e) : ProperDatum where
  sourceOK := universalSource admit body
  targetOK := universalTarget admit payload body
  rel := universalRel admit payload body
  dict := actualUniversalDictionary k b e
  source_of_rel h := h.1
  target_of_rel h := h.2.1
  joinTotal hp hq := ⟨_,_,actualUniversalFirstRun _ _ _ _,actualUniversalSecondRun _ _ _ _ _,
    actualUniversalTarget admit payload body stable hd hp hq⟩
  joinLeft hp hq hf hr := by
    have x := Run.unique hf (actualUniversalFirstRun k b e _)
    subst_vars
    have x := Run.unique hr (actualUniversalSecondRun k b e _ _)
    subst_vars
    refine ⟨hp.1,actualUniversalTarget admit payload body stable hd hp.2.1 hq,?_⟩
    intro x hx
    obtain ⟨v,ps,a,hv,hs,ha,hra⟩ := hp.2.2 x hx
    obtain ⟨qs,c,ht,hc,okc⟩ := hq x hx
    obtain ⟨r,hr,rr⟩ := actualUniversalLeft admit payload body stable hx hd hs ha ht hc hra okc
    exact ⟨v,_,r,hv,actualUniversalSpecRun _ _ _ _ _,hr,rr⟩
  joinRight hp hq hf hr := by
    have x := Run.unique hf (actualUniversalFirstRun k b e _)
    subst_vars
    have x := Run.unique hr (actualUniversalSecondRun k b e _ _)
    subst_vars
    refine ⟨hq.1,actualUniversalTarget admit payload body stable hd hp hq.2.1,?_⟩
    intro x hx
    obtain ⟨v,qs,c,hv,ht,hc,hrc⟩ := hq.2.2 x hx
    obtain ⟨ps,a,hs,ha,oka⟩ := hp x hx
    obtain ⟨r,hr,rr⟩ := actualUniversalRight admit payload body stable hx hd hs ha ht hc oka hrc
    exact ⟨v,_,r,hv,actualUniversalSpecRun _ _ _ _ _,hr,rr⟩

theorem actualUniversalStable (k : Kind) (b : Ty) (e : List Value)
    (hd : ActualProducer admit payload body b e) :
    Stable (actualUniversal admit payload body stable k b e hd) :=
  ⟨universalSourceStable stable,universalTargetStable stable,universalRelStable stable⟩
end ActualUniversal
#print axioms actualUniversal
#print axioms actualUniversalStable
#print axioms actualArrow
#print axioms actualArrowStable
#print axioms joinRenamed
#print axioms actualArrowResultApply
end NativeLongAsk.OrderSemantic