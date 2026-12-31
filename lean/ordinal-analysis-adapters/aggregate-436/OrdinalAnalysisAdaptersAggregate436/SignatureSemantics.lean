import OrdinalAnalysisAdaptersAggregate436.SpeciesSubstitution
import OrdinalAnalysisAdaptersAggregate436.Syntax
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis OrderPotential OrderFormation

inductive Zip {A B : Type} (R : A → B → Prop) : List A → List B → Prop where
  | nil : Zip R [] []
  | cons {a : A} {b : B} {xs : List A} {ys : List B} :
      R a b → Zip R xs ys → Zip R (a::xs) (b::ys)

theorem Zip.length {A B : Type} {R : A→B→Prop} {xs : List A} {ys : List B}
    (h : Zip R xs ys) : xs.length=ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Zip.lookup {A B : Type} {R : A→B→Prop} {xs : List A} {ys : List B}
    (h : Zip R xs ys) {i : Nat} {a : A} (ha : xs[i]?=some a) :
    ∃ b, ys[i]?=some b ∧ R a b := by
  induction h generalizing i with
  | nil => simp at ha
  | cons r _ ih =>
    cases i with
    | zero =>
      simp at ha
      subst a
      exact ⟨_,rfl,r⟩
    | succ i => exact ih ha

theorem Zip.mapLeft {A B C : Type} {R : A→B→Prop} {Q : C→B→Prop}
    {xs : List A} {ys : List B} (h : Zip R xs ys) (f : A→C) (hf : ∀ x y, R x y → Q (f x) y) :
    Zip Q (xs.map f) ys := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => exact .cons (hf _ _ r) ih

theorem Zip.mapRel {A B : Type} {R Q : A→B→Prop} {xs : List A} {ys : List B}
    (h : Zip R xs ys) (f : ∀ a b, R a b → Q a b) : Zip Q xs ys := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => exact .cons (f _ _ r) ih

def ContextDenote (e : List AnySpecies) (Γ : List Ty) (C : List Species) : Prop :=
  Zip (fun a A => Denote e a ⟨.star,A⟩) Γ C

def SourceContext (C : List Species) (v : List Value) : Prop :=
  Zip Species.sourceOK C v

def TargetContext (C : List Species) (v : List Value) : Prop :=
  Zip Species.targetOK C v

inductive RelatedContext : List Species → List Value → List Value → Prop where
  | nil : RelatedContext [] [] []
  | cons {A : Species} {v p : Value} {C : List Species} {vs ps : List Value} :
      A.rel v p → RelatedContext C vs ps → RelatedContext (A::C) (v::vs) (p::ps)

theorem RelatedContext.lookup {C : List Species} {v p : List Value}
    (h : RelatedContext C v p) {i : Nat} {A : Species} (ha : C[i]?=some A) :
    ∃ x y, v[i]?=some x ∧ p[i]?=some y ∧ A.rel x y := by
  induction h generalizing i with
  | nil => simp at ha
  | cons r _ ih =>
    cases i with
    | zero => simp at ha; subst A; exact ⟨_,_,rfl,rfl,r⟩
    | succ i => exact ih ha

theorem RelatedContext.lengths {C : List Species} {v p : List Value} (h : RelatedContext C v p) :
    v.length=C.length ∧ p.length=C.length := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ ih => simp [ih]

/-- A signature is interpreted under every semantic type environment
and every valid valuation of its entire term context. -/
def SourceValid (s : Signature) (t : Term) : Prop :=
  ∀ e C v d A, kindEnv e=s.kinds → ContextDenote e s.context C →
    Denote e s.result ⟨.star,A⟩ → SourceContext C v → RealizingEnv e d →
    ∃ a, Eval t v a ∧ A.sourceOK a

def TargetValid (s : Signature) (t : Term) : Prop :=
  ∀ e C v d A, kindEnv e=s.kinds → ContextDenote e s.context C →
    Denote e s.result ⟨.star,A⟩ → TargetContext C v → RealizingEnv e d →
    ∃ a, Eval t (v++d) a ∧ A.targetOK a

def Majorizes (s : Signature) (t p : Term) : Prop :=
  ∀ e C v w d A, kindEnv e=s.kinds → ContextDenote e s.context C →
    Denote e s.result ⟨.star,A⟩ → RelatedContext C v w → RealizingEnv e d →
    ∃ a b, Eval t v a ∧ Eval p (w++d) b ∧ A.rel a b

theorem ContextDenote.weak {e : List AnySpecies} {Γ : List Ty} {C : List Species}
    (h : ContextDenote e Γ C) (X : AnySpecies) :
    ContextDenote (X::e) (Γ.map (fun a=>a.ren (·+1))) C :=
  h.mapLeft _ (fun _ _ h=>h.weak X)

/-- Every signature denotation at a realized environment has a proper
dictionary. This binds target validity, source validity and embeddings. -/
theorem realizedSpecies {e : List AnySpecies} {t : Ty} {A : Species} {d : List Value}
    (h : Denote e t ⟨.star,A⟩) (hd : RealizingEnv e d) :
    ∃ j, Eval (joinTerm t) d j ∧ A.Implements j := h.dictionary hd

theorem sourceOfRelation {S : Species} {d a p : Value} (h : S.Implements d) (r : S.rel a p) :
    S.sourceOK a := by
  obtain ⟨A,rfl,rfl,_⟩ := h
  exact A.source_of_rel r

theorem targetOfRelation {S : Species} {d a p : Value} (h : S.Implements d) (r : S.rel a p) :
    S.targetOK p := by
  obtain ⟨A,rfl,rfl,_⟩ := h
  exact A.target_of_rel r

theorem targetStableSpecies {S : Species} {d a b : Value} (h : S.Implements d) (r : RenVal a b) :
    S.targetOK a ↔ S.targetOK b := by
  obtain ⟨A,rfl,rfl,st⟩ := h
  exact st.target r

theorem relStableSpecies {S : Species} {d a b p q : Value} (h : S.Implements d)
    (ra : RenVal a b) (rp : RenVal p q) : S.rel a p ↔ S.rel b q := by
  obtain ⟨A,rfl,rfl,st⟩ := h
  exact st.rel ra rp

theorem SourceContext.lookup {C : List Species} {v : List Value}
    (h : SourceContext C v) {i : Nat} {A : Species} (ha : C[i]?=some A) :
    ∃ a, v[i]?=some a ∧ A.sourceOK a := Zip.lookup h ha

theorem TargetContext.lookup {C : List Species} {v : List Value}
    (h : TargetContext C v) {i : Nat} {A : Species} (ha : C[i]?=some A) :
    ∃ a, v[i]?=some a ∧ A.targetOK a := Zip.lookup h ha

theorem appendShift (v d : List Value) : EnvMatch (fun i=>v.length+i) d (v++d) := by
  constructor
  · intro i
    rw [List.getElem?_append_right (by omega)]
    simp
  · intro i x hx
    refine ⟨x,?_,.refl _⟩
    rw [List.getElem?_append_right (by omega)]
    simpa using hx

theorem actualJoinInContext {s : Signature} {e : List AnySpecies} {C : List Species}
    {v d : List Value} {A : Species}
    (hctx : ContextDenote e s.context C) (hv : v.length=C.length)
    (hA : Denote e s.result ⟨.star,A⟩) (hd : RealizingEnv e d) :
    ∃ j j', Eval (joinTerm s.result) d j ∧ Eval (inContext s (joinTerm s.result)) (v++d) j' ∧
      A.Implements j ∧ RenVal j j' := by
  obtain ⟨j,hj,rj⟩ := realizedSpecies hA hd
  have eq : s.context.length=v.length := (Zip.length hctx).trans hv.symm
  have hshift : EnvMatch (fun i=>s.context.length+i) d (v++d) := eq.symm ▸ appendShift v d
  obtain ⟨j',hj',rj'⟩ := hj.forward (.eval (.ren _ _) hshift)
  exact ⟨j,j',hj,hj',rj,rj'⟩

theorem targetJoin {s : Signature} {p q : Term} (hp : TargetValid s p) (hq : TargetValid s q) :
    TargetValid s (joinAt s p q) := by
  intro e C v d A he hc ha hv hd
  obtain ⟨x,hx,okx⟩ := hp e C v d A he hc ha hv hd
  obtain ⟨y,hy,oky⟩ := hq e C v d A he hc ha hv hd
  obtain ⟨j,j',_,hj',rj,rj'⟩ := actualJoinInContext hc (Zip.length hv).symm ha hd
  obtain ⟨P,rfl,rfl,st⟩ := rj
  obtain ⟨f,r,hf,hr,okr⟩ := joinRenamed st rj' okx oky
  exact ⟨r,.app (.app hj' hx hf) hy hr,okr⟩

theorem RelatedContext.source {e : List AnySpecies} {Γ : List Ty} {C : List Species}
    {v p d : List Value} (hc : ContextDenote e Γ C) (hd : RealizingEnv e d)
    (h : RelatedContext C v p) : SourceContext C v := by
  induction hc generalizing v p with
  | nil => cases h; exact .nil
  | cons ha _ ih =>
    cases h with
    | cons hr ht =>
      obtain ⟨j,_,hj⟩ := realizedSpecies ha hd
      exact .cons (sourceOfRelation hj hr) (ih ht)

theorem RelatedContext.target {e : List AnySpecies} {Γ : List Ty} {C : List Species}
    {v p d : List Value} (hc : ContextDenote e Γ C) (hd : RealizingEnv e d)
    (h : RelatedContext C v p) : TargetContext C p := by
  induction hc generalizing v p with
  | nil => cases h; exact .nil
  | cons ha _ ih =>
    cases h with
    | cons hr ht =>
      obtain ⟨j,_,hj⟩ := realizedSpecies ha hd
      exact .cons (targetOfRelation hj hr) (ih ht)

theorem majorJoinLeft {s : Signature} {t p q : Term}
    (hp : Majorizes s t p) (hq : TargetValid s q) : Majorizes s t (joinAt s p q) := by
  intro e C v w d A he hc ha hv hd
  obtain ⟨a,x,hx,hpx,rel⟩ := hp e C v w d A he hc ha hv hd
  obtain ⟨y,hy,oky⟩ := hq e C w d A he hc ha (hv.target hc hd) hd
  obtain ⟨j,j',_,hj',rj,rj'⟩ := actualJoinInContext hc hv.lengths.2 ha hd
  obtain ⟨P,rfl,rfl,st⟩ := rj
  obtain ⟨f,r,hf,hr,okr⟩ := joinRenamed st rj' (P.target_of_rel rel) oky
  exact ⟨a,r,hx,.app (.app hj' hpx hf) hy hr,joinRenamedLeft st rj' rel oky hf hr⟩

theorem majorJoinRight {s : Signature} {t p q : Term}
    (hp : TargetValid s p) (hq : Majorizes s t q) : Majorizes s t (joinAt s p q) := by
  intro e C v w d A he hc ha hv hd
  obtain ⟨x,hx,okx⟩ := hp e C w d A he hc ha (hv.target hc hd) hd
  obtain ⟨a,y,ha',hy,rel⟩ := hq e C v w d A he hc ha hv hd
  obtain ⟨j,j',_,hj',rj,rj'⟩ := actualJoinInContext hc hv.lengths.2 ha hd
  obtain ⟨P,rfl,rfl,st⟩ := rj
  obtain ⟨f,r,hf,hr,okr⟩ := joinRenamed st rj' okx (P.target_of_rel rel)
  exact ⟨a,r,ha',.app (.app hj' hx hf) hy hr,joinRenamedRight st rj' okx rel hf hr⟩

theorem premiseOK {g : Nat} {s : Signature} (r : Rule g s) (i : Fin (premises s r.val).length) :
    signatureOK g ((premises s r.val).get i)=true := by
  have h := r.property
  simp [ruleCheck] at h
  exact h.1.2 _ (List.get_mem _ _)

theorem Denote.eqSpec {e : List AnySpecies} {t : Ty} {A B : Species}
    (h : Denote e t ⟨.star,A⟩) (h' : Denote e t ⟨.star,B⟩) : A=B :=
  eq_of_heq (Sigma.mk.inj (h.unique h')).2

theorem sourceRuleValid {g : Nat} {s : Signature} (r : Rule g s)
    (p : (i : Fin (premises s r.val).length) → Term)
    (hp : ∀ i, SourceValid ((premises s r.val).get i) (p i)) :
    SourceValid s (assemble s r.val p) := by
  obtain ⟨r,hr⟩ := r
  have hs : signatureOK g s=true := ruleResult ⟨r,hr⟩
  have hlocal : localCheck g s r = true := by simp [ruleCheck] at hr; exact hr.2
  cases r with
  | var i =>
    intro e C v d A he hc ha hv hd
    have hi : s.context[i]?=some s.result := by simpa [localCheck] using hlocal
    obtain ⟨B,hB,hB'⟩ := Zip.lookup hc hi
    have eq := ha.eqSpec hB'
    subst B
    obtain ⟨x,hx,ok⟩ := hv.lookup hB
    exact ⟨x,.var hx,ok⟩
  | lam a b =>
    intro e C v d A he hc ha hv hd
    simp [localCheck] at hlocal
    rw [hlocal.1] at ha
    cases ha with
    | arr hA hB =>
      refine ⟨.closure (p ⟨0,by simp [premises]⟩) v,.lam _ _ _,?_⟩
      intro x hx
      obtain ⟨y,hy,ok⟩ := hp ⟨0,by simp [premises]⟩ e (_::C) (x::v) d _ he
        (.cons hA hc) hB (.cons hx hv) hd
      exact ⟨y,.closure hy,ok⟩
  | app a =>
    intro e C v d A he hc ha hv hd
    have ka : Kinded s.kinds a .star := (inferSound (by simpa [localCheck] using hlocal)).kinded
    obtain ⟨B,hB⟩ := Denote.total ka he
    obtain ⟨f,hf,okf⟩ := hp ⟨0,by simp [premises]⟩ e C v d _ he hc (.arr hB ha) hv hd
    obtain ⟨x,hx,okx⟩ := hp ⟨1,by simp [premises]⟩ e C v d _ he hc hB hv hd
    obtain ⟨y,hy,oky⟩ := okf x okx
    exact ⟨y,.app hf hx hy,oky⟩
  | gen k b =>
    intro e C v d A he hc ha hv hd
    simp [localCheck] at hlocal
    rw [hlocal] at ha
    cases ha with
    | all hB =>
      refine ⟨.poly (p ⟨0,by simp [premises]⟩) v,.gen _ _ _,?_⟩
      intro x
      obtain ⟨y,hy,ok⟩ := hp ⟨0,by simp [premises]⟩ (⟨k,x.val.1⟩::e) C v (x.val.2::d) _
        (by rw [kindEnvCons,he]; rfl) (hc.weak ⟨k,x.val.1⟩) (hB x.val.1) hv (hd.cons x.property)
      exact ⟨y,.poly hy,ok⟩
  | spec k b a =>
    intro e C v d A he hc ha hv hd
    simp [localCheck] at hlocal
    rw [hlocal.1] at ha
    have kA := (inferSound hlocal.2).kinded
    obtain ⟨X,hX⟩ := Denote.total kA he
    obtain ⟨j,_,rj⟩ := hX.dictionary hd
    have kF := (signatureResult (premiseOK (g:=g) (s:=s) ⟨.spec k b a,hr⟩ ⟨0,by simp [premises]⟩)).kinded
    obtain ⟨F,hF⟩ := Denote.total kF he
    cases hF with
    | all hB =>
      have hres := (hB X).plug hX
      have eq := ha.eqSpec hres
      subst A
      obtain ⟨f,hf,okf⟩ := hp ⟨0,by simp [premises]⟩ e C v d _ he hc (.all hB) hv hd
      let x : Admitted k := ⟨⟨X,j⟩,rj⟩
      obtain ⟨y,hy,oky⟩ := okf x
      exact ⟨y,.spec hf hy,oky⟩
  | conv a =>
    intro e C v d A he hc ha hv hd
    have ka := (signatureResult (premiseOK (g:=g) (s:=s) ⟨.conv a,hr⟩ ⟨0,by simp [premises]⟩)).kinded
    simp [localCheck,reductionsExact] at hlocal
    have ha' : Denote e a ⟨.star,A⟩ := by
      exact hlocal.elim (fun h => h.elim (fun eq=>eq.symm ▸ ha)
        (fun st=>Denote.stepBack st (he.symm ▸ ka) ha)) (fun st=>ha.step st)
    exact hp ⟨0,by simp [premises]⟩ e C v d A he hc ha' hv hd

theorem moveDictionaryEq (v d : List Value) (x : Value) (i : Nat) :
    (v++x::d)[i]? = (x::v++d)[moveDictionary v.length i]? := by
  unfold moveDictionary
  split
  next hi =>
    simp [List.getElem?_append_left,hi]
  next hi =>
    split
    next eq =>
      subst i
      simp
    next neq =>
      have gt : v.length < i := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hi) (Ne.symm neq)
      cases i with
      | zero => omega
      | succ j =>
        have le : v.length ≤ j := Nat.le_of_lt_succ gt
        rw [List.getElem?_append_right (by omega)]
        have eq : j+1-v.length = (j-v.length)+1 := by omega
        rw [eq]
        simp [List.getElem?_append_right,le]

theorem moveDictionaryEnv (v d : List Value) (x : Value) :
    EnvMatch (moveDictionary v.length) (v++x::d) (x::v++d) :=
  ⟨fun i=>by rw [moveDictionaryEq v d x i],
   fun i w hw=>⟨w,(moveDictionaryEq v d x i).symm.trans hw,.refl _⟩⟩

theorem targetRuleValid {g : Nat} {s : Signature} (r : Rule g s)
    (p : (i : Fin (premises s r.val).length) → Term)
    (hp : ∀ i, TargetValid ((premises s r.val).get i) (p i)) :
    TargetValid s (assemblePotential s r.val p) := by
  obtain ⟨r,hr⟩ := r
  have hs : signatureOK g s=true := ruleResult ⟨r,hr⟩
  have hlocal : localCheck g s r = true := by simp [ruleCheck] at hr; exact hr.2
  cases r with
  | var i =>
    intro e C v d A he hc ha hv hd
    have hi : s.context[i]?=some s.result := by simpa [localCheck] using hlocal
    obtain ⟨B,hB,hB'⟩ := Zip.lookup hc hi
    have eq := ha.eqSpec hB'
    subst B
    obtain ⟨x,hx,ok⟩ := hv.lookup hB
    have hi : i<v.length := (List.getElem?_eq_some_iff.mp hx).choose
    exact ⟨x,.var (by rwa [List.getElem?_append_left hi]),ok⟩
  | lam a b =>
    intro e C v d A he hc ha hv hd
    simp [localCheck] at hlocal
    rw [hlocal.1] at ha
    cases ha with
    | arr hA hB =>
      refine ⟨.closure (p ⟨0,by simp [premises]⟩) (v++d),.lam _ _ _,?_⟩
      intro x hx
      obtain ⟨y,hy,ok⟩ := hp ⟨0,by simp [premises]⟩ e (_::C) (x::v) d _ he
        (.cons hA hc) hB (.cons hx hv) hd
      exact ⟨y,.closure hy,ok⟩
  | app a =>
    intro e C v d A he hc ha hv hd
    have ka : Kinded s.kinds a .star := (inferSound (by simpa [localCheck] using hlocal)).kinded
    obtain ⟨B,hB⟩ := Denote.total ka he
    obtain ⟨f,hf,okf⟩ := hp ⟨0,by simp [premises]⟩ e C v d _ he hc (.arr hB ha) hv hd
    obtain ⟨x,hx,okx⟩ := hp ⟨1,by simp [premises]⟩ e C v d _ he hc hB hv hd
    obtain ⟨y,hy,oky⟩ := okf x okx
    exact ⟨y,.app hf hx hy,oky⟩
  | gen k b =>
    intro e C v d A he hc ha hv hd
    simp [localCheck] at hlocal
    rw [hlocal] at ha
    cases ha with
    | all hB =>
      refine ⟨.poly (.lam (dict k (.var 0)) ((p ⟨0,by simp [premises]⟩).ren (moveDictionary s.context.length))) (v++d),.gen _ _ _,?_⟩
      intro x
      obtain ⟨y,hy,ok⟩ := hp ⟨0,by simp [premises]⟩ (⟨k,x.val.1⟩::e) C v (x.val.2::d) _
        (by rw [kindEnvCons,he]; rfl) (hc.weak ⟨k,x.val.1⟩) (hB x.val.1) hv (hd.cons x.property)
      have eq : s.context.length=v.length := (Zip.length hc).trans (Zip.length hv)
      have hm : EnvMatch (moveDictionary s.context.length) (v++x.val.2::d) (x.val.2::v++d) :=
        eq.symm ▸ moveDictionaryEnv v d x.val.2
      obtain ⟨y',hy',rr⟩ := hy.forward (.eval (.ren _ _) hm)
      obtain ⟨j,_,hj⟩ := realizedSpecies (hB x.val.1) (hd.cons x.property)
      exact ⟨_,y',.poly (.lam _ _ _),.closure hy',(targetStableSpecies hj rr).mp ok⟩
  | spec k b a =>
    intro e C v d A he hc ha hv hd
    simp [localCheck] at hlocal
    rw [hlocal.1] at ha
    have kA := (inferSound hlocal.2).kinded
    obtain ⟨X,hX⟩ := Denote.total kA he
    obtain ⟨j,hj,rj⟩ := hX.dictionary hd
    have eq : s.context.length=v.length := (Zip.length hc).trans (Zip.length hv)
    have hshift : EnvMatch (fun i=>s.context.length+i) d (v++d) := eq.symm ▸ appendShift v d
    obtain ⟨j',hj',rj'⟩ := hj.forward (.eval (.ren _ _) hshift)
    have kF := (signatureResult (premiseOK (g:=g) (s:=s) ⟨.spec k b a,hr⟩ ⟨0,by simp [premises]⟩)).kinded
    obtain ⟨F,hF⟩ := Denote.total kF he
    cases hF with
    | all hB =>
      have hres := (hB X).plug hX
      have eq := ha.eqSpec hres
      subst A
      obtain ⟨f,hf,okf⟩ := hp ⟨0,by simp [premises]⟩ e C v d _ he hc (.all hB) hv hd
      let x : Admitted k := ⟨⟨X,j⟩,rj⟩
      obtain ⟨z,y,hz,hy,oky⟩ := okf x
      obtain ⟨y',hy',rr⟩ := hy.forward (.app (.refl _) rj')
      obtain ⟨j'',_,himpl⟩ := realizedSpecies (hB X) (hd.cons rj)
      exact ⟨y',.app (.spec hf hz) hj' hy',(targetStableSpecies himpl rr).mp oky⟩
  | conv a =>
    intro e C v d A he hc ha hv hd
    have ka := (signatureResult (premiseOK (g:=g) (s:=s) ⟨.conv a,hr⟩ ⟨0,by simp [premises]⟩)).kinded
    simp [localCheck,reductionsExact] at hlocal
    have ha' : Denote e a ⟨.star,A⟩ := by
      exact hlocal.elim (fun h => h.elim (fun eq=>eq.symm ▸ ha)
        (fun st=>Denote.stepBack st (he.symm ▸ ka) ha)) (fun st=>ha.step st)
    exact hp ⟨0,by simp [premises]⟩ e C v d A he hc ha' hv hd

theorem majorRule {g : Nat} {s : Signature} (r : Rule g s)
    (p q : (i : Fin (premises s r.val).length) → Term)
    (hp : ∀ i, SourceValid ((premises s r.val).get i) (p i))
    (hq : ∀ i, TargetValid ((premises s r.val).get i) (q i))
    (hm : ∀ i, Majorizes ((premises s r.val).get i) (p i) (q i)) :
    Majorizes s (assemble s r.val p) (assemblePotential s r.val q) := by
  have hsvalid := sourceRuleValid r p hp
  have htvalid := targetRuleValid r q hq
  obtain ⟨r,hr⟩ := r
  have hlocal : localCheck g s r = true := by simp [ruleCheck] at hr; exact hr.2
  cases r with
  | var i =>
    intro e C v w d A he hc ha hv hd
    have hi : s.context[i]?=some s.result := by simpa [localCheck] using hlocal
    obtain ⟨B,hB,hB'⟩ := Zip.lookup hc hi
    have eq := ha.eqSpec hB'
    subst B
    obtain ⟨x,y,hx,hy,ok⟩ := hv.lookup hB
    have hi : i<w.length := (List.getElem?_eq_some_iff.mp hy).choose
    exact ⟨x,y,.var hx,.var (by rwa [List.getElem?_append_left hi]),ok⟩
  | lam a b =>
    intro e C v w d A he hc ha hv hd
    obtain ⟨f,hf,okf⟩ := hsvalid e C v d A he hc ha (hv.source hc hd) hd
    obtain ⟨g,hg,okg⟩ := htvalid e C w d A he hc ha (hv.target hc hd) hd
    simp [localCheck] at hlocal
    rw [hlocal.1] at ha
    cases ha with
    | arr hA hB =>
      have ef := hf.unique (.lam _ _ _)
      have eg := hg.unique (.lam _ _ _)
      subst f; subst g
      refine ⟨_,_,hf,hg,okf,okg,?_⟩
      intro x y hxy
      obtain ⟨u,z,hu,hz,hrel⟩ := hm ⟨0,by simp [premises]⟩ e (_::C) (x::v) (y::w) d _ he
        (.cons hA hc) hB (.cons hxy hv) hd
      exact ⟨u,z,.closure hu,.closure hz,hrel⟩
  | app a =>
    intro e C v w d A he hc ha hv hd
    have ka : Kinded s.kinds a .star := (inferSound (by simpa [localCheck] using hlocal)).kinded
    obtain ⟨B,hB⟩ := Denote.total ka he
    obtain ⟨f,g,hf,hg,okf⟩ := hm ⟨0,by simp [premises]⟩ e C v w d _ he hc (.arr hB ha) hv hd
    obtain ⟨x,y,hx,hy,okx⟩ := hm ⟨1,by simp [premises]⟩ e C v w d _ he hc hB hv hd
    obtain ⟨u,z,hu,hz,ok⟩ := okf.2.2 x y okx
    exact ⟨u,z,.app hf hx hu,.app hg hy hz,ok⟩
  | gen k b =>
    intro e C v w d A he hc ha hv hd
    obtain ⟨f,hf,okf⟩ := hsvalid e C v d A he hc ha (hv.source hc hd) hd
    obtain ⟨p',hp',okp'⟩ := htvalid e C w d A he hc ha (hv.target hc hd) hd
    simp [localCheck] at hlocal
    rw [hlocal] at ha
    cases ha with
    | all hB =>
      have ef := hf.unique (.gen _ _ _)
      have eg := hp'.unique (.gen _ _ _)
      subst f; subst p'
      refine ⟨_,_,hf,hp',okf,okp',?_⟩
      intro x
      obtain ⟨u,z,hu,hz,hrel⟩ := hm ⟨0,by simp [premises]⟩ (⟨k,x.val.1⟩::e) C v w (x.val.2::d) _
        (by rw [kindEnvCons,he]; rfl) (hc.weak ⟨k,x.val.1⟩) (hB x.val.1) hv (hd.cons x.property)
      have eq : s.context.length=w.length := (Zip.length hc).trans hv.lengths.2.symm
      have hm : EnvMatch (moveDictionary s.context.length) (w++x.val.2::d) (x.val.2::w++d) :=
        eq.symm ▸ moveDictionaryEnv w d x.val.2
      obtain ⟨z',hz',rr⟩ := hz.forward (.eval (.ren _ _) hm)
      obtain ⟨j,_,hj⟩ := realizedSpecies (hB x.val.1) (hd.cons x.property)
      exact ⟨u,_,z',.poly hu,.poly (.lam _ _ _),.closure hz',(relStableSpecies hj (.refl _) rr).mp hrel⟩
  | spec k b a =>
    intro e C v w d A he hc ha hv hd
    simp [localCheck] at hlocal
    rw [hlocal.1] at ha
    have kA := (inferSound hlocal.2).kinded
    obtain ⟨X,hX⟩ := Denote.total kA he
    obtain ⟨j,hj,rj⟩ := hX.dictionary hd
    have eq : s.context.length=w.length := (Zip.length hc).trans hv.lengths.2.symm
    have hshift : EnvMatch (fun i=>s.context.length+i) d (w++d) := eq.symm ▸ appendShift w d
    obtain ⟨j',hj',rj'⟩ := hj.forward (.eval (.ren _ _) hshift)
    have kF := (signatureResult (premiseOK (g:=g) (s:=s) ⟨.spec k b a,hr⟩ ⟨0,by simp [premises]⟩)).kinded
    obtain ⟨F,hF⟩ := Denote.total kF he
    cases hF with
    | all hB =>
      have hres := (hB X).plug hX
      have eq := ha.eqSpec hres
      subst A
      obtain ⟨f,p',hf,hp',ok⟩ := hm ⟨0,by simp [premises]⟩ e C v w d _ he hc (.all hB) hv hd
      let x : Admitted k := ⟨⟨X,j⟩,rj⟩
      obtain ⟨u,z,y,hu,hz,hy,hr⟩ := ok.2.2 x
      obtain ⟨y',hy',rr⟩ := hy.forward (.app (.refl _) rj')
      obtain ⟨j'',_,himpl⟩ := realizedSpecies (hB X) (hd.cons rj)
      exact ⟨u,y',.spec hf hu,.app (.spec hp' hz) hj' hy',(relStableSpecies himpl (.refl _) rr).mp hr⟩
  | conv a =>
    intro e C v w d A he hc ha hv hd
    have ka := (signatureResult (premiseOK (g:=g) (s:=s) ⟨.conv a,hr⟩ ⟨0,by simp [premises]⟩)).kinded
    simp [localCheck,reductionsExact] at hlocal
    have ha' : Denote e a ⟨.star,A⟩ :=
      hlocal.elim (fun h => h.elim (fun eq=>eq.symm ▸ ha)
        (fun st=>Denote.stepBack st (he.symm ▸ ka) ha)) (fun st=>ha.step st)
    exact hm ⟨0,by simp [premises]⟩ e C v w d A he hc ha' hv hd
#print axioms majorRule
#print axioms targetRuleValid
#print axioms sourceRuleValid
#print axioms majorJoinLeft
#print axioms majorJoinRight
#print axioms targetJoin
end NativeLongAsk.OrderSemantic