import OrdinalAnalysisAdaptersAggregate436.Evaluator

/-! Actual semantic data and join contracts for pure ordinal operators.
Validity of every unselected potential is explicit. The relation is
Prop-valued to allow impredicative quantification over concrete data;
the base carries actual (host-level) order-embedding existence. -/
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis

structure ProperDatum where
  sourceOK : Value → Prop
  targetOK : Value → Prop
  rel : Value → Value → Prop
  dict : Value
  source_of_rel : ∀ {a p}, rel a p → sourceOK a
  target_of_rel : ∀ {a p}, rel a p → targetOK p
  joinTotal : ∀ {p q}, targetOK p → targetOK q →
    ∃ f r, Apply dict p f ∧ Apply f q r ∧ targetOK r
  joinLeft : ∀ {a p q f r}, rel a p → targetOK q →
    Apply dict p f → Apply f q r → rel a r
  joinRight : ∀ {a p q f r}, targetOK p → rel a q →
    Apply dict p f → Apply f q r → rel a r

def groundOK (a : Value) : Prop := ∃ A, Meaning a A

def groundRel (a p : Value) : Prop :=
  ∃ A B, Meaning a A ∧ Meaning p B ∧ Nonempty (RelationalEmbedding A B)

def ground : ProperDatum where
  sourceOK := groundOK
  targetOK := groundOK
  rel := groundRel
  dict := .plus
  source_of_rel := by rintro _ _ ⟨A,B,ha,hp,e⟩; exact ⟨A,ha⟩
  target_of_rel := by rintro _ _ ⟨A,B,ha,hp,e⟩; exact ⟨B,hp⟩
  joinTotal := by
    rintro p q ⟨P,hp⟩ ⟨Q,hq⟩
    exact ⟨_,_,.plus _,.plusLeft _ _,_,.add hp hq⟩
  joinLeft := by
    rintro a p q f r ⟨A,P,ha,hp,⟨e⟩⟩ ⟨Q,hq⟩ h₁ h₂
    cases h₁
    cases h₂
    exact ⟨A,_,ha,.add hp hq,⟨RelationalEmbedding.comp e (RelationalOrder.additionLeft P Q)⟩⟩
  joinRight := by
    rintro a p q f r ⟨P,hp⟩ ⟨A,Q,ha,hq,⟨e⟩⟩ h₁ h₂
    cases h₁
    cases h₂
    exact ⟨A,_,ha,.add hp hq,⟨RelationalEmbedding.comp e (RelationalOrder.additionRight P Q)⟩⟩

theorem groundRelExact {a p : Value} {A P : RelationalOrder.{0}}
    (h : ground.rel a p) (ha : Meaning a A) (hp : Meaning p P) :
    Nonempty (RelationalEmbedding A P) := by
  obtain ⟨B,Q,hb,hq,e⟩ := h
  rw [Meaning.unique ha hb,Meaning.unique hp hq]
  exact e

def arrowSource (A B : ProperDatum) (f : Value) : Prop :=
  ∀ x, A.sourceOK x → ∃ y, Apply f x y ∧ B.sourceOK y

def arrowTarget (A B : ProperDatum) (p : Value) : Prop :=
  ∀ x, A.targetOK x → ∃ y, Apply p x y ∧ B.targetOK y

def arrowRel (A B : ProperDatum) (f p : Value) : Prop :=
  arrowSource A B f ∧ arrowTarget A B p ∧
  ∀ x y, A.rel x y → ∃ a b, Apply f x a ∧ Apply p y b ∧ B.rel a b

/-- Actual pointwise dictionary body; types are irrelevant to this
erased evaluator. The four environment fields are x, q, p, and the
codomain dictionary. -/
def pointwiseBody : Term :=
  .app (.app (.var 3) (.app (.var 2) (.var 0))) (.app (.var 1) (.var 0))

def pointwiseDict (d : Value) : Value :=
  .closure (.lam (.var 0) (.lam (.var 0) pointwiseBody)) [d]

def pointwiseFirst (d p : Value) : Value :=
  .closure (.lam (.var 0) pointwiseBody) [p,d]

def pointwiseResult (d p q : Value) : Value :=
  .closure pointwiseBody [q,p,d]

theorem pointwiseFirstRun (d p : Value) :
    Apply (pointwiseDict d) p (pointwiseFirst d p) :=
  .closure (.lam _ _ _)

theorem pointwiseSecondRun (d p q : Value) :
    Apply (pointwiseFirst d p) q (pointwiseResult d p q) :=
  .closure (.lam _ _ _)

theorem pointwiseApply {d p q x a b f r : Value}
    (hp : Apply p x a) (hq : Apply q x b)
    (h₁ : Apply d a f) (h₂ : Apply f b r) :
    Apply (pointwiseResult d p q) x r :=
  .closure (.app (.app (.var rfl) (.app (.var rfl) (.var rfl) hp) h₁)
    (.app (.var rfl) (.var rfl) hq) h₂)

theorem pointwiseTarget {A B : ProperDatum} {p q : Value}
    (hp : arrowTarget A B p) (hq : arrowTarget A B q) :
    arrowTarget A B (pointwiseResult B.dict p q) := by
  intro x hx
  obtain ⟨a,ha,oka⟩ := hp x hx
  obtain ⟨b,hb,okb⟩ := hq x hx
  obtain ⟨f,r,h₁,h₂,okr⟩ := B.joinTotal oka okb
  exact ⟨r,pointwiseApply ha hb h₁ h₂,okr⟩

theorem pointwiseLeft {A B : ProperDatum} {v p q : Value}
    (hp : arrowRel A B v p) (hq : arrowTarget A B q) :
    arrowRel A B v (pointwiseResult B.dict p q) := by
  refine ⟨hp.1,pointwiseTarget hp.2.1 hq,?_⟩
  intro x y hxy
  obtain ⟨a,b,ha,hb,e⟩ := hp.2.2 x y hxy
  obtain ⟨c,hc,okc⟩ := hq y (A.target_of_rel hxy)
  obtain ⟨f,r,h₁,h₂,okr⟩ := B.joinTotal (B.target_of_rel e) okc
  exact ⟨a,r,ha,pointwiseApply hb hc h₁ h₂,B.joinLeft e okc h₁ h₂⟩

theorem pointwiseRight {A B : ProperDatum} {v p q : Value}
    (hp : arrowTarget A B p) (hq : arrowRel A B v q) :
    arrowRel A B v (pointwiseResult B.dict p q) := by
  refine ⟨hq.1,pointwiseTarget hp hq.2.1,?_⟩
  intro x y hxy
  obtain ⟨a,c,ha,hc,e⟩ := hq.2.2 x y hxy
  obtain ⟨b,hb,okb⟩ := hp y (A.target_of_rel hxy)
  obtain ⟨f,r,h₁,h₂,okr⟩ := B.joinTotal okb (B.target_of_rel e)
  exact ⟨a,r,ha,pointwiseApply hb hc h₁ h₂,B.joinRight okb e h₁ h₂⟩

def arrow (A B : ProperDatum) : ProperDatum where
  sourceOK := arrowSource A B
  targetOK := arrowTarget A B
  rel := arrowRel A B
  dict := pointwiseDict B.dict
  source_of_rel h := h.1
  target_of_rel h := h.2.1
  joinTotal hp hq := ⟨_,_,pointwiseFirstRun _ _,pointwiseSecondRun _ _ _,pointwiseTarget hp hq⟩
  joinLeft hp hq h₁ h₂ := by
    have e := Run.unique h₁ (pointwiseFirstRun _ _)
    subst_vars
    have e' := Run.unique h₂ (pointwiseSecondRun _ _ _)
    subst_vars
    exact pointwiseLeft hp hq
  joinRight hp hq h₁ h₂ := by
    have e := Run.unique h₁ (pointwiseFirstRun _ _)
    subst_vars
    have e' := Run.unique h₂ (pointwiseSecondRun _ _ _)
    subst_vars
    exact pointwiseRight hp hq

section Universal
variable {D : Type} (admit : D → Prop) (payload : D → Value)
variable (body : D → ProperDatum)

def universalSource (f : Value) : Prop :=
  ∀ x, admit x → ∃ a, Specialize f a ∧ (body x).sourceOK a

def universalTarget (p : Value) : Prop :=
  ∀ x, admit x → ∃ a b, Specialize p a ∧ Apply a (payload x) b ∧ (body x).targetOK b

def universalRel (f p : Value) : Prop :=
  universalSource admit body f ∧ universalTarget admit payload body p ∧
  ∀ x, admit x → ∃ a b c, Specialize f a ∧ Specialize p b ∧ Apply b (payload x) c ∧ (body x).rel a c

/-- Actual erased body for the impredicative join: the environment is
dictionary argument, second alternative, first alternative, body
dictionary producer. No type inspection occurs. -/
def universalBody : Term :=
  .app (.app (.app (.var 3) (.var 0))
    (.app (.spec (.var 2) (.var 0)) (.var 0)))
    (.app (.spec (.var 1) (.var 0)) (.var 0))

def universalDict (j : Value) : Value :=
  .closure (.lam (.var 0) (.gen .star (.lam (.var 0) universalBody))) [j]

def universalFirst (j p : Value) : Value :=
  .closure (.gen .star (.lam (.var 0) universalBody)) [p,j]

def universalResult (j p q : Value) : Value :=
  .poly (.lam (.var 0) universalBody) [q,p,j]

def universalSpecialized (j p q : Value) : Value :=
  .closure universalBody [q,p,j]

theorem universalFirstRun (j p : Value) :
    Apply (universalDict j) p (universalFirst j p) := .closure (.lam _ _ _)

theorem universalSecondRun (j p q : Value) :
    Apply (universalFirst j p) q (universalResult j p q) := .closure (.gen _ _ _)

theorem universalSpecRun (j p q : Value) :
    Specialize (universalResult j p q) (universalSpecialized j p q) :=
  .poly (.lam _ _ _)

theorem universalApply {j p q x d ps qs a b f r : Value}
    (hd : Apply j x d) (hp : Specialize p ps) (ha : Apply ps x a)
    (hq : Specialize q qs) (hb : Apply qs x b)
    (h₁ : Apply d a f) (h₂ : Apply f b r) :
    Apply (universalSpecialized j p q) x r :=
  .closure (.app (.app (.app (.var rfl) (.var rfl) hd)
    (.app (.spec (.var rfl) hp) (.var rfl) ha) h₁)
    (.app (.spec (.var rfl) hq) (.var rfl) hb) h₂)

/-- The body dictionary producer is actual executable semantic
application data for every admissible argument, not an oracle for
semantic relation membership. -/
def Producer (j : Value) : Prop :=
  ∀ x, admit x → Apply j (payload x) (body x).dict

theorem universalTargetJoin {j p q : Value}
    (hj : Producer admit payload body j)
    (hp : universalTarget admit payload body p)
    (hq : universalTarget admit payload body q) :
    universalTarget admit payload body (universalResult j p q) := by
  intro x hx
  obtain ⟨ps,a,hs,ha,oka⟩ := hp x hx
  obtain ⟨qs,b,ht,hb,okb⟩ := hq x hx
  obtain ⟨f,r,h₁,h₂,okr⟩ := (body x).joinTotal oka okb
  exact ⟨_,r,universalSpecRun _ _ _, universalApply (hj x hx) hs ha ht hb h₁ h₂,okr⟩

theorem universalLeft {j v p q : Value}
    (hj : Producer admit payload body j)
    (hp : universalRel admit payload body v p)
    (hq : universalTarget admit payload body q) :
    universalRel admit payload body v (universalResult j p q) := by
  refine ⟨hp.1,universalTargetJoin admit payload body hj hp.2.1 hq,?_⟩
  intro x hx
  obtain ⟨a,ps,b,ha,hs,hb,e⟩ := hp.2.2 x hx
  obtain ⟨qs,c,ht,hc,okc⟩ := hq x hx
  obtain ⟨f,r,h₁,h₂,okr⟩ := (body x).joinTotal ((body x).target_of_rel e) okc
  exact ⟨a,_,r,ha,universalSpecRun _ _ _,
    universalApply (hj x hx) hs hb ht hc h₁ h₂,(body x).joinLeft e okc h₁ h₂⟩

theorem universalRight {j v p q : Value}
    (hj : Producer admit payload body j)
    (hp : universalTarget admit payload body p)
    (hq : universalRel admit payload body v q) :
    universalRel admit payload body v (universalResult j p q) := by
  refine ⟨hq.1,universalTargetJoin admit payload body hj hp hq.2.1,?_⟩
  intro x hx
  obtain ⟨a,qs,c,ha,ht,hc,e⟩ := hq.2.2 x hx
  obtain ⟨ps,b,hs,hb,okb⟩ := hp x hx
  obtain ⟨f,r,h₁,h₂,okr⟩ := (body x).joinTotal okb ((body x).target_of_rel e)
  exact ⟨a,_,r,ha,universalSpecRun _ _ _,
    universalApply (hj x hx) hs hb ht hc h₁ h₂,(body x).joinRight okb e h₁ h₂⟩

/-- Impredicative universal relation: D may be the whole concrete
datum type of an admitted finite kind. Prop-valued relation preserves
universe level; the body producer is explicit semantic evidence. -/
def universal (j : Value) (hj : Producer admit payload body j) : ProperDatum where
  sourceOK := universalSource admit body
  targetOK := universalTarget admit payload body
  rel := universalRel admit payload body
  dict := universalDict j
  source_of_rel h := h.1
  target_of_rel h := h.2.1
  joinTotal hp hq := ⟨_,_,universalFirstRun _ _,universalSecondRun _ _ _,
    universalTargetJoin admit payload body hj hp hq⟩
  joinLeft hp hq h₁ h₂ := by
    have e := Run.unique h₁ (universalFirstRun _ _)
    subst_vars
    have e' := Run.unique h₂ (universalSecondRun _ _ _)
    subst_vars
    exact universalLeft admit payload body hj hp hq
  joinRight hp hq h₁ h₂ := by
    have e := Run.unique h₁ (universalFirstRun _ _)
    subst_vars
    have e' := Run.unique h₂ (universalSecondRun _ _ _)
    subst_vars
    exact universalRight admit payload body hj hp hq

end Universal

#print axioms universal
#print axioms groundRelExact
#print axioms arrow
end NativeLongAsk.OrderSemantic
