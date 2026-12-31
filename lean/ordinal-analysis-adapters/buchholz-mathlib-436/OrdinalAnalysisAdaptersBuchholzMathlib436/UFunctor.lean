import OrdinalAnalysisAdaptersBuchholzMathlib436.URelativeWellOrder
import OrdinalAnalysis.OperatorClosure
set_option autoImplicit false
universe u
namespace OrdinalAnalysis.BuchholzTail
open ParameterFreeReaders.Buchholz.Relative
open ClassicalBuchholz.RelativeInterpretation
open ClassicalBuchholz.URemainder
variable {A B C : RelationalOrder.{u}}

theorem labelIrrefl (A : RelationalOrder.{u}) (a : Label A.lt) : ¬a.before a := by
  rintro (h|⟨_,u,v,hu,hv,h⟩)
  · exact Nat.lt_irrefl _ h
  · have e := Option.some.inj (hu.symm.trans hv)
    subst v
    exact before_irrefl A.irrefl _ h

theorem labelTotal (A : RelationalOrder.{u}) (a b : Label A.lt) :
    a=b∨a.before b∨b.before a := by
  rcases a with ⟨n,hn,x,hx⟩
  rcases b with ⟨m,hm,y,hy⟩
  rcases Nat.lt_trichotomy n m with l|e|r
  · right;left;left
    cases x <;> cases y <;> simp [Label.tag] <;> omega
  · subst m
    cases x <;> cases y
    · exact .inl rfl
    · right;right;left;simp [Label.tag]
    · right;left;left;simp [Label.tag]
    · rename_i u v
      rcases before_total A.total u v with e|l|r
      · subst v;exact .inl rfl
      · exact .inr (.inl (.inr ⟨rfl,u,v,rfl,rfl,l⟩))
      · exact .inr (.inr (.inr ⟨rfl,v,u,rfl,rfl,r⟩))
  · right;right;left
    cases x <;> cases y <;> simp [Label.tag] <;> omega

def uOrder (A : RelationalOrder.{u}) : RelationalOrder.{u} where
  Carrier := Label A.lt
  lt := Label.before
  irrefl:=labelIrrefl A
  trans:=fun _ _ _=>labelTrans A.trans
  total:=labelTotal A

def mapU (f : RelationalEmbedding A B) : Label A.lt→Label B.lt :=
  mapLabel f.embed (fun a b h=>(f.exact a b).mpr h)

theorem mapU_injective (f : RelationalEmbedding A B) : Function.Injective (mapU f) := by
  intro a b e
  rcases a with ⟨n,hn,x,hx⟩
  rcases b with ⟨m,hm,y,hy⟩
  have hm' : n=m := congrArg Label.n e
  subst m
  have hd := congrArg Label.data e
  cases x <;> cases y <;> simp [mapU,mapLabel] at hd
  · rfl
  · rename_i v w
    have eq:=map_injective f.injective hd
    subst w;rfl

theorem mapU_exact (f : RelationalEmbedding A B) (a b : Label A.lt) :
    (mapU f a).before (mapU f b)↔a.before b := by
  constructor
  · rintro (lt|⟨hn,u,v,hu,hv,h⟩)
    · left
      simpa only [mapU,mapLabel_tag] using lt
    · cases ha:a.data with
      | none=>simp [mapU,mapLabel,ha] at hu
      | some x=>
        cases hb:b.data with
        | none=>simp [mapU,mapLabel,hb] at hv
        | some y=>
          have eu : map f.embed x=u := by simpa [mapU,mapLabel,ha] using hu
          have ev : map f.embed y=v := by simpa [mapU,mapLabel,hb] using hv
          subst u;subst v
          exact .inr ⟨hn,x,y,ha,hb,map_before_reflect f.embed f.injective
            (fun a b h=>(f.exact a b).mp h) _ _ h⟩
  · exact mapLabel_before f.embed (fun x y h=>(f.exact x y).mpr h)

theorem labelEq {A : RelationalOrder.{u}} {a b : Label A.lt}
    (hn : a.n=b.n) (hd : a.data=b.data) : a=b := by
  cases a;cases b;cases hn;cases hd;rfl

def uFunctor : OrderFunctor.{u} where
  obj := uOrder
  map f := {embed:=mapU f,injective:=fun _ _ h=>mapU_injective f h,exact:=mapU_exact f}
  identity := by
    intro A a
    rcases a with ⟨n,hn,x,hx⟩
    cases x
    · rfl
    · rename_i w
      change mapU (RelationalEmbedding.id A) _=_
      apply labelEq
      · rfl
      · exact congrArg some (map_id w)
  composition := by
    intro A B C f g a
    rcases a with ⟨n,hn,x,hx⟩
    cases x
    · rfl
    · rename_i w
      change mapU (RelationalEmbedding.comp f g) _=mapU g (mapU f _)
      apply labelEq
      · rfl
      · exact congrArg some (map_comp f.embed g.embed w)

def uSupport : Capability.Operator.FiniteSupport uFunctor.{u} where
  support _ a:=a.support
  natural:=by
    intro A B f x b
    change Label A.lt at x
    change b∈(mapU f x).support ↔ ∃ a, a∈x.support ∧ f.embed a=b
    rw [mapU,mapLabel_support,List.mem_map]
  range:=by
    intro A B f y
    change (∃ x,mapU f x=y)↔_
    constructor
    · rintro ⟨x,rfl⟩ b hb
      rw [mapU,mapLabel_support] at hb
      obtain ⟨a,_,e⟩:=List.mem_map.mp hb
      exact ⟨a,e⟩
    · intro hs
      rcases y with ⟨n,hn,d,hv⟩
      cases d with
      | none=>exact ⟨⟨n,hn,none,by intro a h;cases h⟩,rfl⟩
      | some w=>
        obtain ⟨v,hv',e⟩:=map_legal_range f.embed f.injective
          (fun a b h=>(f.exact a b).mp h) w (hv w rfl) hs
        refine ⟨⟨n,hn,some v,fun a h=>by cases h;exact hv'⟩,?_⟩
        simp [mapU,mapLabel,e]

-- The exact prefix operator and tail are assembled using an actual
-- Extended label, rather than a code-indexed ordering of proofs.
def extendedOrder (F : OrderFunctor.{u}) (A : RelationalOrder.{u}) : RelationalOrder.{u} where
  Carrier:=Extended A.lt (F.obj A).Carrier
  lt:=Extended.before (F.obj A).lt
  irrefl:=by intro a;cases a <;> simp [Extended.before,labelIrrefl,(F.obj A).irrefl]
  trans:=by
    intro a b c h k
    cases a <;> cases b <;> cases c <;> simp [Extended.before] at h k ⊢
    · exact labelTrans A.trans h k
    · exact (F.obj A).trans _ _ _ h k
  total:=by
    intro a b
    cases a <;> cases b
    all_goals try (first | exact Or.inl rfl | exact Or.inr (Or.inl trivial) | exact Or.inr (Or.inr trivial))
    case prefix.prefix a b =>
      rcases labelTotal A a b with e|h|h
      · exact .inl (congrArg Extended.prefix e)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    case tail.tail a b =>
      rcases (F.obj A).total a b with e|h|h
      · exact .inl (congrArg Extended.tail e)
      · exact .inr (.inl h)
      · exact .inr (.inr h)

def extendedMap (F : OrderFunctor.{u}) (f : RelationalEmbedding A B) :
    RelationalEmbedding (extendedOrder F A) (extendedOrder F B) where
  embed
    | .prefix a=>.prefix (mapU f a)
    | .separator=>.separator
    | .tail a=>.tail ((F.map f).embed a)
  injective:=by
    intro a b e
    cases a <;> cases b <;> try contradiction
    case prefix.prefix a b=>exact congrArg Extended.prefix (mapU_injective f (Extended.prefix.inj e))
    case separator.separator=>rfl
    case tail.tail a b=>exact congrArg Extended.tail ((F.map f).injective _ _ (Extended.tail.inj e))
  exact:=by
    intro a b
    cases a <;> cases b <;> try rfl
    · exact mapU_exact f _ _
    · exact (F.map f).exact _ _

def extendedFunctor (F : OrderFunctor.{u}) : OrderFunctor.{u} where
  obj:=extendedOrder F
  map:=extendedMap F
  identity:=by
    intro A a
    cases a
    · exact congrArg Extended.prefix (uFunctor.identity A _)
    · rfl
    · exact congrArg Extended.tail (F.identity A _)
  composition:=by
    intro A B C f g a
    cases a
    · exact congrArg Extended.prefix (uFunctor.composition f g _)
    · rfl
    · exact congrArg Extended.tail (F.composition f g _)

def extendedSupport (F : OrderFunctor.{u}) (S : Capability.Operator.FiniteSupport F) :
    Capability.Operator.FiniteSupport (extendedFunctor F) where
  support A a:=a.support (S.support A)
  natural:=by
    intro A B f x b
    cases x with
    | «prefix» a=>exact uSupport.natural f a b
    | separator=>simp [Extended.support,extendedFunctor,extendedMap]
    | tail a=>exact S.natural f a b
  range:=by
    intro A B f y
    constructor
    · rintro ⟨x,rfl⟩ b hb
      cases x with
      | «prefix» a=>
        obtain ⟨v,_,e⟩:=(uSupport.natural f a b).mp hb
        exact ⟨v,e⟩
      | separator=>cases hb
      | tail a=>
        obtain ⟨v,_,e⟩:=(S.natural f a b).mp hb
        exact ⟨v,e⟩
    · intro hs
      cases y with
      | «prefix» a=>
        obtain ⟨x,e⟩ := (uSupport.range f a).mpr hs
        exact ⟨.prefix x,congrArg Extended.prefix e⟩
      | separator=>exact ⟨.separator,rfl⟩
      | tail a=>
        obtain ⟨x,e⟩ := (S.range f a).mpr hs
        exact ⟨.tail x,congrArg Extended.tail e⟩
#print axioms uSupport
#print axioms extendedSupport
end OrdinalAnalysis.BuchholzTail
