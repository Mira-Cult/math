import OrdinalAnalysisAdaptersAggregate436.TypedNumeralRelation
import OrderTypeDenotation
import OrderGradedTyping
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrderFormation OrderGradedTyping OrderPotential
open NativeLongAsk.TypeDenotation

def StableValueRelation.all (k : Kind) (F : KindCarrier StableValueRelation k→StableValueRelation) :
    StableValueRelation where
  rel f g := ∀ X,∃ a b,Specialize f a ∧ Specialize g b ∧ (F X).rel a b
  congr := by
    intro a b c d ra rc
    constructor
    · intro h X
      obtain ⟨p,q,hp,hq,hr⟩ := h X
      obtain ⟨p',hp',rp⟩ := hp.transport ra
      obtain ⟨q',hq',rq⟩ := hq.transport rc
      exact ⟨p',q',hp',hq',((F X).congr rp rq).mp hr⟩
    · intro h X
      obtain ⟨p,q,hp,hq,hr⟩ := h X
      obtain ⟨p',hp',rp⟩ := hp.transport ra.symm
      obtain ⟨q',hq',rq⟩ := hq.transport rc.symm
      exact ⟨p',q',hp',hq',((F X).congr rp rq).mp hr⟩

def relationalAlgebra : TypeAlgebra :=
  ⟨StableValueRelation,addressEquality,StableValueRelation.arrow,StableValueRelation.all⟩

abbrev RelEnv := List (Any relationalAlgebra)
abbrev RelDenote := TypeDenotation.Denote relationalAlgebra

/-- Every conversion edge carries both well-kinded endpoints. There
is no appeal to arbitrary ungraded TyEq through ill-kinded terms. -/
theorem conversionDenote {L : TypeAlgebra} {g : Nat} {Δ : List Kind} {k : Kind} {a b : Ty}
    (h : Conversion g Δ k a b) {e : List (Any L)} (he : TypeDenotation.kindEnv e=Δ) {S : KindCarrier L.proper k} :
    TypeDenotation.Denote L e a ⟨k,S⟩ ↔ TypeDenotation.Denote L e b ⟨k,S⟩ := by
  induction h with
  | refl=>rfl
  | edge h ha hb =>
    exact ⟨fun h' => h'.step h,fun h' => TypeDenotation.Denote.stepBack h (he.symm ▸ ha.kinded) h'⟩
  | symm _ ih=>exact ih.symm
  | trans _ _ ih ig=>exact ih.trans ig

def RelatedEnv (e : RelEnv) (Γ : List Ty) (v w : List Value) : Prop :=
  ∀ (i : Nat) (a : Ty),Γ[i]?=some a→∀ S : StableValueRelation,RelDenote e a ⟨.star,S⟩→
    ∃ x y,v[i]?=some x ∧ w[i]?=some y ∧ S.rel x y

theorem RelatedEnv.cons {e : RelEnv} {Γ : List Ty} {v w : List Value} {a : Ty}
    {A : StableValueRelation} (h : RelatedEnv e Γ v w) (ha : RelDenote e a ⟨.star,A⟩)
    {x y : Value} (hr : A.rel x y) : RelatedEnv e (a::Γ) (x::v) (y::w) := by
  intro i b hb B hB
  cases i with
  | zero =>
    simp at hb;subst b
    have eq : A=B := eq_of_heq (Sigma.mk.inj (ha.unique hB)).2
    subst B
    exact ⟨x,y,rfl,rfl,hr⟩
  | succ i=>exact h _ _ hb _ hB

theorem RelatedEnv.typeWeak {e : RelEnv} {Γ : List Ty} {v w : List Value}
    (h : RelatedEnv e Γ v w) (k : Kind) (X : KindCarrier StableValueRelation k)
    (hΓ : ∀ (i : Nat) (a : Ty),Γ[i]?=some a→Kinded (TypeDenotation.kindEnv e) a .star) :
    RelatedEnv (⟨k,X⟩::e) (Γ.map (fun a=>a.ren (·+1))) v w := by
  intro i a ha A hA
  rw [List.getElem?_map] at ha
  cases hb : Γ[i]? with
  | none=>simp [hb] at ha
  | some b=>
    simp [hb] at ha
    subst a
    obtain ⟨B,hB⟩ := TypeDenotation.Denote.total (L:=relationalAlgebra) (hΓ _ _ hb) rfl
    have eq : B=A := eq_of_heq (Sigma.mk.inj ((hB.weak ⟨k,X⟩).unique hA)).2
    subst A
    exact h _ _ hb _ hB

/-- Parametricity of every pure graded term in arbitrary stable
higher-kind relational environments. The actual evaluator appears
in each local arrow and universal clause. -/
theorem GTyped.relational {g : Nat} {Δ : List Kind} {Γ : List Ty} {t : Term} {a : Ty}
    (h : GTyped g Δ Γ t a) (hp : Pure t) (hc : ContextOK g Δ)
    {e : RelEnv} (he : TypeDenotation.kindEnv e=Δ)
    (hΓ : ∀ (i : Nat) (a : Ty),Γ[i]?=some a→Kinded Δ a .star)
    {v w : List Value} (hr : RelatedEnv e Γ v w) :
    ∃ A : StableValueRelation,RelDenote e a ⟨.star,A⟩ ∧
      ∃ x y,Eval t v x ∧ Eval t w y ∧ A.rel x y := by
  induction h generalizing e v w with
  | @var Δ Γ i a h ha =>
    obtain ⟨A,hA⟩ := TypeDenotation.Denote.total (L:=relationalAlgebra) ha.kinded he
    obtain ⟨x,y,hx,hy,hr⟩ := hr _ _ h _ hA
    exact ⟨A,hA,x,y,.var hx,.var hy,hr⟩
  | @lam Δ Γ a b m ha hm ih =>
    cases hp with
    | lam hp =>
      obtain ⟨A,hA⟩ := TypeDenotation.Denote.total (L:=relationalAlgebra) ha.kinded he
      obtain ⟨B,hB⟩ := TypeDenotation.Denote.total (L:=relationalAlgebra) (hm.result hc).kinded he
      refine ⟨A.arrow B,.arr hA hB,_,_,.lam _ _ _,.lam _ _ _,?_⟩
      intro x y hxy
      have hΓ' : ∀ (i : Nat) (c : Ty),(a::Γ)[i]?=some c→Kinded Δ c .star := by
        intro i c hc'
        cases i with
        | zero=>simp at hc';subst c;exact ha.kinded
        | succ i=>exact hΓ _ _ hc'
      obtain ⟨B',hB',z₁,z₂,h₁,h₂,r⟩ := ih hp hc he hΓ' (hr.cons hA hxy)
      have eq : B'=B := eq_of_heq (Sigma.mk.inj (hB'.unique hB)).2
      subst B'
      exact ⟨z₁,z₂,.closure h₁,.closure h₂,r⟩
  | @app Δ Γ f x a b hf hx iff ia =>
    cases hp with
    | app hpf hpx =>
      obtain ⟨F,hF,f₁,f₂,hf₁,hf₂,rf⟩ := iff hpf hc he hΓ hr
      obtain ⟨A',hA',x₁,x₂,hx₁,hx₂,rx⟩ := ia hpx hc he hΓ hr
      cases hF with
      | @arr _ _ _ A B hA hB =>
        have eq : A'=A := eq_of_heq (Sigma.mk.inj (hA'.unique hA)).2
        subst A'
        obtain ⟨z₁,z₂,h₁,h₂,r⟩ := rf x₁ x₂ rx
        exact ⟨B,hB,z₁,z₂,.app hf₁ hx₁ h₁,.app hf₂ hx₂ h₂,r⟩
  | @gen Δ Γ k b m hk hm ih =>
    cases hp with
    | gen hp =>
      have hΓ' : ∀ (i : Nat) (a : Ty),(Γ.map (fun a=>a.ren (·+1)))[i]?=some a→Kinded (k::Δ) a .star := by
        intro i a hi
        rw [List.getElem?_map] at hi
        cases h : Γ[i]? with
        | none=>simp [h] at hi
        | some b=>simp [h] at hi;subst a;exact kindWeak (hΓ _ _ h) _
      have hX := fun X : KindCarrier StableValueRelation k =>
        ih hp (hc.cons hk) (e:=⟨k,X⟩::e) (by change k::TypeDenotation.kindEnv e=k::Δ; rw [he])
          hΓ' (hr.typeWeak k X (fun i a h=>he.symm ▸ hΓ i a h))
      let F : KindCarrier StableValueRelation k→StableValueRelation := fun X=>Classical.choose (hX X)
      have hF : ∀ X,RelDenote (⟨k,X⟩::e) b ⟨.star,F X⟩ := fun X=>(Classical.choose_spec (hX X)).1
      refine ⟨StableValueRelation.all k F,.all hF,_,_,.gen _ _ _,.gen _ _ _,?_⟩
      intro X
      obtain ⟨a,b,ha,hb,hr⟩ := (Classical.choose_spec (hX X)).2
      exact ⟨a,b,.poly ha,.poly hb,hr⟩
  | @spec Δ Γ f k b a hf ha ih =>
    cases hp with
    | spec hp =>
      obtain ⟨F,hF,f₁,f₂,hf₁,hf₂,rf⟩ := ih hp hc he hΓ hr
      cases hF with
      | @all _ _ _ G hG =>
        obtain ⟨X,hX⟩ := TypeDenotation.Denote.total (L:=relationalAlgebra) ha.kinded he
        obtain ⟨p,q,hp,hq,r⟩ := rf X
        exact ⟨G X,(hG X).plug hX,p,q,.spec hf₁ hp,.spec hf₂ hq,r⟩
  | ask hf ih=>cases hp
  | conv hm c ih =>
    obtain ⟨A,hA,x,y,hx,hy,r⟩ := ih hp hc he hΓ hr
    exact ⟨A,(conversionDenote c he).mp hA,x,y,hx,hy,r⟩

def cpsNumeralRelation (R : StableValueRelation) : StableValueRelation :=
  StableValueRelation.all .star (fun X=>
    let F:=X.arrow (R.comp X)
    R.comp (F.arrow (R.comp F)))

theorem denoteCPSNumeral {e : RelEnv} {R : Ty} {A : StableValueRelation}
    (hR : RelDenote e R ⟨.star,A⟩) :
    RelDenote e (OrderCPS.V R CN) ⟨.star,cpsNumeralRelation A⟩ := by
  unfold CN OrderCPS.V cpsNumeralRelation
  apply TypeDenotation.Denote.all
  intro X
  have h := hR.weak ⟨.star,X⟩
  have x : RelDenote (⟨.star,X⟩::e) (.var 0) ⟨.star,X⟩ := .var rfl
  have cX := TypeDenotation.Denote.arr (TypeDenotation.Denote.arr x h) h
  have f := TypeDenotation.Denote.arr x cX
  have cF := TypeDenotation.Denote.arr (TypeDenotation.Denote.arr f h) h
  have g := TypeDenotation.Denote.arr f cF
  exact TypeDenotation.Denote.arr (TypeDenotation.Denote.arr g h) h

theorem dynamicLiteralRelationAt {e : RelEnv} {R : Ty} {A Q : StableValueRelation}
    (hR : RelDenote e R ⟨.star,A⟩) (hQ : RelDenote e (OrderCPS.V R CN) ⟨.star,Q⟩)
    (T U : Ty) (n : Nat) (p q : List Value) :
    Q.rel (cpsNumeralValue T n p) (literalNumeralValue U n q) := by
  have eq : Q=cpsNumeralRelation A := eq_of_heq (Sigma.mk.inj (hQ.unique (denoteCPSNumeral hR))).2
  subst Q
  exact dynamicLiteralNumeralRelated T U A n p q

#print axioms dynamicLiteralRelationAt
#print axioms GTyped.relational
#print axioms conversionDenote
end NativeLongAsk.OrderSemantic