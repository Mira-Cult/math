import OrdinalAnalysisAdaptersAggregate436.OpenAggregateRelabel
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis Capability.Operator OrderPotential OrderFormation
universe u

theorem stageNone {g b : Nat} (h : openStageTerm g b=none) : stageShape g b=.zero := by
  unfold openStageTerm stageShape at *
  cases he : (semanticAlgebra g).synth b b openRoot <;> simp_all

inductive StageAdmits (g b k : Nat) : Address→Prop where
  | intro {t v a} : openStageTerm g b=some t → Eval t parameterEnv v → OpenAdmits k v a → StageAdmits g b k a

theorem stageAddressRep (g b k : Nat) :
    (∀ (x : ((stageFunctor.{u} g b).obj (RelationalOrder.finite k)).Carrier),
      StageAdmits g b k ((stageShape g b).name k x)) ∧
    (∀ a,StageAdmits g b k a→∃ x : ((stageFunctor.{u} g b).obj (RelationalOrder.finite k)).Carrier,
      (stageShape g b).name k x=a) ∧
    (∀ (x y : ((stageFunctor.{u} g b).obj (RelationalOrder.finite k)).Carrier),
      (stageShape g b).name k x=(stageShape g b).name k y→x=y) ∧
    (∀ (x y : ((stageFunctor.{u} g b).obj (RelationalOrder.finite k)).Carrier),
      Address.before ((stageShape g b).name k x) ((stageShape g b).name k y)=true ↔
      ((stageFunctor.{u} g b).obj (RelationalOrder.finite k)).lt x y) := by
  cases ht : openStageTerm g b with
  | none=>
    have he:=stageNone ht
    unfold stageFunctor
    rw [he]
    simp only [Shape.functor]
    refine ⟨?_,?_,?_,?_⟩
    · intro x; exact Fin.elim0 x.down
    · intro a h; cases h with | intro h _ _=>rw [ht] at h; contradiction
    · intro x; exact Fin.elim0 x.down
    · intro x; exact Fin.elim0 x.down
  | some t=>
    obtain ⟨v,hv,hs⟩:=stageShapeExact ht
    obtain ⟨rep,hn⟩:=ShapeMeaning.functorRep.{u} hs k
    refine ⟨?_,?_,?_,?_⟩
    · intro x
      rw [←hn]
      exact .intro ht hv (rep.valid x)
    · intro a h
      cases h with
      | intro ht' hv' ha =>
        rw [ht] at ht'
        cases ht'
        have e:=Run.unique hv' hv
        subst_vars
        obtain ⟨x,hx⟩:=rep.complete _ ha
        exact ⟨x,hn ▸ hx⟩
    · rw [←hn]
      exact rep.injective
    · rw [←hn]
      exact rep.exact

inductive PrefixAdmits (g n k : Nat) : Address→Prop where
  | base (i : Nat) : PrefixAdmits g n k (.left (.indexed (2*i+1) .unit))
  | body (b : Nat) {a : Address} : b≤n → StageAdmits g b k a → PrefixAdmits g n k (.right (.indexed (2*b+1) (.left a)))
  | sep (b : Nat) : b≤n → PrefixAdmits g n k (.right (.indexed (2*b+1) (.right .unit)))

noncomputable def prefixName (g n k : Nat) : ((prefixFunctor.{u} g n).obj (RelationalOrder.finite k)).Carrier → Address
  | ⟨⟨false⟩,x⟩=>.left (.indexed (2*x.down+1) .unit)
  | ⟨⟨true⟩,⟨b,⟨⟨false⟩,x⟩⟩⟩=>.right (.indexed (2*b.down.val+1) (.left ((stageShape g b.down.val).name k x)))
  | ⟨⟨true⟩,⟨b,⟨⟨true⟩,_⟩⟩⟩=>.right (.indexed (2*b.down.val+1) (.right .unit))

theorem prefixNameValid (g n k : Nat) (x : ((prefixFunctor.{u} g n).obj (RelationalOrder.finite k)).Carrier) :
    PrefixAdmits g n k (prefixName g n k x) := by
  obtain ⟨⟨i⟩,x⟩:=x
  cases i
  · exact .base x.down
  · obtain ⟨b,⟨⟨j⟩,x⟩⟩:=x
    cases j
    · exact .body _ (by have h:=b.down.isLt; omega) ((stageAddressRep.{u} g b.down.val k).1 x)
    · exact .sep _ (by have h:=b.down.isLt; omega)

theorem prefixNameComplete (g n k : Nat) (a : Address) (h : PrefixAdmits g n k a) :
    ∃ x : ((prefixFunctor.{u} g n).obj (RelationalOrder.finite k)).Carrier,prefixName g n k x=a := by
  cases h with
  | base i=>exact ⟨⟨⟨false⟩,⟨i⟩⟩,rfl⟩
  | body b hb ha=>
    obtain ⟨x,hx⟩:=(stageAddressRep.{u} g b k).2.1 _ ha
    exact ⟨⟨⟨true⟩,⟨⟨⟨b,by omega⟩⟩,⟨⟨false⟩,x⟩⟩⟩,by simp [prefixName,hx]⟩
  | sep b hb=>exact ⟨⟨⟨true⟩,⟨⟨⟨b,by omega⟩⟩,⟨⟨true⟩,⟨()⟩⟩⟩⟩,rfl⟩

theorem prefixNameInjective (g n k : Nat) (x y : ((prefixFunctor.{u} g n).obj (RelationalOrder.finite k)).Carrier)
    (h : prefixName g n k x=prefixName g n k y) : x=y := by
  obtain ⟨⟨i⟩,x⟩:=x
  obtain ⟨⟨j⟩,y⟩:=y
  cases i <;> cases j
  · obtain ⟨a⟩:=x
    obtain ⟨b⟩:=y
    simp [prefixName] at h
    have e : a=b := by omega
    subst b; rfl
  · obtain ⟨b,⟨⟨j⟩,y⟩⟩:=y
    cases j <;> simp [prefixName] at h
  · obtain ⟨b,⟨⟨i⟩,x⟩⟩:=x
    cases i <;> simp [prefixName] at h
  · obtain ⟨⟨a⟩,⟨⟨i⟩,x⟩⟩:=x
    obtain ⟨⟨b⟩,⟨⟨j⟩,y⟩⟩:=y
    cases i <;> cases j <;> simp [prefixName] at h
    · have e : a=b := Fin.ext (by have hh:=h.1; omega)
      subst b
      have e := (stageAddressRep.{u} g a.val k).2.2.1 _ _ h.2
      subst y; rfl
    · have e : a=b := Fin.ext (by omega)
      subst b
      cases x; cases y; rfl


noncomputable def blockName (g b k : Nat) :
    (((stageFunctor.{u} g b).binarySum (OrderFunctor.constant RelationalOrder.singleton)).obj (RelationalOrder.finite k)).Carrier → Address
  | ⟨⟨false⟩,x⟩=>.left ((stageShape g b).name k x)
  | ⟨⟨true⟩,_⟩=>.right .unit

theorem blockExact (g b k : Nat)
    (x y : (((stageFunctor.{u} g b).binarySum (OrderFunctor.constant RelationalOrder.singleton)).obj (RelationalOrder.finite k)).Carrier) :
    Address.before (blockName g b k x) (blockName g b k y)=true ↔
      (((stageFunctor.{u} g b).binarySum (OrderFunctor.constant RelationalOrder.singleton)).obj (RelationalOrder.finite k)).lt x y := by
  obtain ⟨⟨i⟩,x⟩:=x
  obtain ⟨⟨j⟩,y⟩:=y
  cases i <;> cases j
  · simp only [blockName,Address.before,(stageAddressRep.{u} g b k).2.2.2]
    constructor
    · exact fun h=>PSigma.Lex.right _ h
    · intro h; cases h with
      | left _ _ h=>exact False.elim (RelationalOrder.two.irrefl _ h)
      | right _ h=>exact h
  · exact ⟨fun _=>.left _ _ ⟨rfl,rfl⟩,fun _=>by simp [blockName,Address.before]⟩
  · constructor
    · intro h; simp [blockName,Address.before] at h
    · intro h; cases h with | left _ _ h=>exact False.elim (Bool.noConfusion h.1)
  · constructor
    · intro h; simp [blockName,Address.before] at h
    · intro h; cases h with
      | left _ _ h=>exact False.elim (RelationalOrder.two.irrefl _ h)
      | right _ h=>exact False.elim h

theorem prefixNameExact (g n k : Nat) (x y : ((prefixFunctor.{u} g n).obj (RelationalOrder.finite k)).Carrier) :
    Address.before (prefixName g n k x) (prefixName g n k y)=true ↔
      ((prefixFunctor.{u} g n).obj (RelationalOrder.finite k)).lt x y := by
  obtain ⟨⟨i⟩,x⟩:=x
  obtain ⟨⟨j⟩,y⟩:=y
  cases i <;> cases j
  · obtain ⟨a⟩:=x
    obtain ⟨b⟩:=y
    simp only [prefixName,Address.before,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.false_eq_true, and_false,or_false]
    constructor
    · intro h
      exact .right _ (by change a<b; omega)
    · intro h; cases h with
      | left _ _ h=> exact False.elim (RelationalOrder.two.irrefl _ h)
      | right _ h=>change a<b at h; omega
  · obtain ⟨b,⟨⟨j⟩,y⟩⟩:=y
    cases j <;> exact ⟨fun _=>.left _ _ ⟨rfl,rfl⟩,fun _=>by simp [prefixName,Address.before]⟩
  · obtain ⟨b,⟨⟨i⟩,x⟩⟩:=x
    cases i
    · constructor
      · intro h; simp [prefixName,Address.before] at h
      · intro h; cases h with | left _ _ h=>exact False.elim (Bool.noConfusion h.1)
    · constructor
      · intro h; simp [prefixName,Address.before] at h
      · intro h; cases h with | left _ _ h=>exact False.elim (Bool.noConfusion h.1)
  · obtain ⟨⟨a⟩,x⟩:=x
    obtain ⟨⟨b⟩,y⟩:=y
    have e1 : prefixName g n k ⟨⟨true⟩,⟨⟨a⟩,x⟩⟩=.right (.indexed (2*a.val+1) (blockName g a.val k x)) := by
      obtain ⟨⟨i⟩,x⟩:=x
      cases i <;> rfl
    have e2 : prefixName g n k ⟨⟨true⟩,⟨⟨b⟩,y⟩⟩=.right (.indexed (2*b.val+1) (blockName g b.val k y)) := by
      obtain ⟨⟨i⟩,y⟩:=y
      cases i <;> rfl
    rw [e1,e2]
    simp only [Address.before,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro (h|⟨he,h⟩)
      · exact .right _ (.left _ _ (by change a.val<b.val; omega))
      · have he' : a=b := Fin.ext (by omega)
        subst b
        exact .right _ (.right _ ((blockExact.{u} g a.val k x y).mp h))
    · intro h
      cases h with
      | left _ _ h=>exact False.elim (RelationalOrder.two.irrefl _ h)
      | right _ h=>
        cases h with
        | left _ _ h=>exact Or.inl (by change a.val<b.val at h; omega)
        | right _ h=>exact Or.inr ⟨rfl,(blockExact.{u} g a.val k _ _).mpr h⟩


theorem prefixNameSupport (g n k : Nat) (x : ((prefixFunctor.{u} g n).obj (RelationalOrder.finite k)).Carrier) :
    atoms (prefixName g n k x)=((prefixSpec g n).support.support (RelationalOrder.finite k) x).map (fun a=>a.down.val) := by
  obtain ⟨⟨i⟩,x⟩:=x
  cases i
  · simp [prefixName,atoms]
    rfl
  · obtain ⟨⟨b⟩,⟨⟨j⟩,x⟩⟩:=x
    cases j
    · simp [prefixName,atoms]
      exact (stageShape g b.val).nameSupport k x
    · simp [prefixName,atoms]
      rfl

theorem prefixNameMap (g n k l : Nat) (p : Nat→Nat)
    (f : RelationalEmbedding (RelationalOrder.finite.{u} k) (RelationalOrder.finite l))
    (hp : ∀ i : Fin k,(f.embed ⟨i⟩).down.val=p i.val)
    (x : ((prefixFunctor.{u} g n).obj (RelationalOrder.finite k)).Carrier) :
    prefixName g n l (((prefixFunctor g n).map f).embed x)=relabel p (prefixName g n k x) := by
  obtain ⟨⟨i⟩,x⟩:=x
  cases i
  · simp [prefixName,relabel]
    rfl
  · obtain ⟨⟨b⟩,⟨⟨j⟩,x⟩⟩:=x
    cases j
     
    · change (((stageShape g b.val).functor).obj (RelationalOrder.finite k)).Carrier at x
      change Address.right (.indexed (2*b.val+1) (.left ((stageShape g b.val).name l (((stageShape g b.val).functor.map f).embed x))))=
        relabel p (.right (.indexed (2*b.val+1) (.left ((stageShape g b.val).name k x))))
      rw [(stageShape g b.val).nameMap k l p f hp]
      simp [relabel]
    · simp [prefixName,relabel]
      rfl

end NativeLongAsk.OrderSemantic.OpenAggregate
