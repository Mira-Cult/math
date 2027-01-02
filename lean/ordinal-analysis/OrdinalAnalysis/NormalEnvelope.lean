import OrdinalAnalysis.NormalOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
namespace OrdinalAnalysis
universe u
open Capability.Operator

namespace NormalEnvelope

def cut (A:RelationalOrder.{u})(x:A.Carrier):RelationalOrder.{u}:=
  A.suborder (fun y=>A.lt y x)

def cutMap {A B:RelationalOrder.{u}}(f:RelationalEmbedding A B)(x:A.Carrier):
    RelationalEmbedding (cut A x) (cut B (f.embed x)) where
  embed y:=⟨f.embed y.val,(f.exact _ _).mpr y.property⟩
  injective _ _ h:=Subtype.ext (f.injective _ _ (congrArg Subtype.val h))
  exact a b:=f.exact a.val b.val

def fiberFunctor (D:OrderFunctor.{u}):OrderFunctor.{u}:=
  (OrderFunctor.constant RelationalOrder.singleton).binarySum D

def fiber (D:OrderFunctor.{u})(A:RelationalOrder.{u})(x:A.Carrier):RelationalOrder.{u}:=
  (fiberFunctor D).obj (cut A x)

def object (D:OrderFunctor.{u})(A:RelationalOrder.{u}):RelationalOrder.{u}:=
  RelationalOrder.indexedSum A (fiber D A)

def map (D:OrderFunctor.{u}){A B:RelationalOrder.{u}}(f:RelationalEmbedding A B):
    RelationalEmbedding (object D A) (object D B):=
  RelationalOrder.reindexMap f (fun x=>(fiberFunctor D).map (cutMap f x))

/-- Turn any finite-support order functor into a normal one by
the scalar envelope ∑_{x<X}(1+D(X↾x)). -/
def functor (D:OrderFunctor.{u}):OrderFunctor.{u} where
  obj:=object D
  map:=map D
  identity:=by
    rintro A ⟨x,y⟩
    have e:cutMap (RelationalEmbedding.id A) x=RelationalEmbedding.id (cut A x):=
      RelationalEmbedding.extensional (fun _=>rfl)
    change @PSigma.mk A.Carrier (fun a=>(fiber D A a).Carrier) x (((fiberFunctor D).map (cutMap (RelationalEmbedding.id A) x)).embed y)= @PSigma.mk A.Carrier (fun a=>(fiber D A a).Carrier) x y
    rw [e,(fiberFunctor D).identity]
  composition:=by
    rintro A B C f g ⟨x,y⟩
    have e:cutMap (f.comp g) x=(cutMap f x).comp (cutMap g (f.embed x)):=
      RelationalEmbedding.extensional (fun _=>rfl)
    change @PSigma.mk C.Carrier (fun a=>(fiber D C a).Carrier) (g.embed (f.embed x)) (((fiberFunctor D).map (cutMap (f.comp g) x)).embed y)=
      @PSigma.mk C.Carrier (fun a=>(fiber D C a).Carrier) (g.embed (f.embed x)) (((fiberFunctor D).map (cutMap g (f.embed x))).embed (((fiberFunctor D).map (cutMap f x)).embed y))
    rw [e,(fiberFunctor D).composition]

def fiberSpec {D:OrderFunctor.{u}}(h:DilatorSpec D):DilatorSpec (fiberFunctor D):=
  (DilatorSpec.constant RelationalOrder.singleton_wf).binarySum h

def supportList {D:OrderFunctor.{u}}(h:DilatorSpec D)(A:RelationalOrder.{u})
    (y:(object D A).Carrier):List A.Carrier:=
  y.1::((fiberSpec h).support.support (cut A y.1) y.2).map Subtype.val

def support {D:OrderFunctor.{u}}(h:DilatorSpec D):FiniteSupport (functor D) where
  support:=supportList h
  natural:=by
    rintro A B f ⟨x,y⟩ b
    change b ∈ f.embed x::((fiberSpec h).support.support (cut B (f.embed x))
      (((fiberFunctor D).map (cutMap f x)).embed y)).map Subtype.val ↔
      ∃ a,a∈x::((fiberSpec h).support.support (cut A x) y).map Subtype.val ∧ f.embed a=b
    constructor
    · intro hb
      rcases List.mem_cons.mp hb with eq|hb
      · exact ⟨x,List.mem_cons_self ..,eq.symm⟩
      · obtain ⟨v,hv,e⟩:=List.mem_map.mp hb
        obtain ⟨u,hu,k⟩:=((fiberSpec h).support.natural (cutMap f x) y v).mp hv
        exact ⟨u.val,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u,hu,rfl⟩),(congrArg Subtype.val k).trans e⟩
    · rintro ⟨a,ha,e⟩
      rcases List.mem_cons.mp ha with eq|ha
      · exact List.mem_cons.mpr (.inl (e.symm.trans (congrArg f.embed eq)))
      · obtain ⟨u,hu,k⟩:=List.mem_map.mp ha
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(cutMap f x).embed u,
          ((fiberSpec h).support.natural (cutMap f x) y _).mpr ⟨u,hu,rfl⟩,(congrArg f.embed k).trans e⟩)
  range:=by
    rintro A B f ⟨x,y⟩
    constructor
    · rintro ⟨p,hp⟩ b hb
      rw [←hp] at hb
      rcases p with ⟨a,z⟩
      change b ∈ f.embed a::((fiberSpec h).support.support (cut B (f.embed a))
        (((fiberFunctor D).map (cutMap f a)).embed z)).map Subtype.val at hb
      rcases List.mem_cons.mp hb with e|hb
      · exact ⟨a,e.symm⟩
      · obtain ⟨v,hv,he⟩:=List.mem_map.mp hb
        obtain ⟨u,_,e⟩:=((fiberSpec h).support.natural (cutMap f a) z v).mp hv
        exact ⟨u.val,(congrArg Subtype.val e).trans he⟩
    · intro H
      obtain ⟨a,e⟩:=H x (List.mem_cons_self ..)
      subst x
      have r:∀ b,b∈(fiberSpec h).support.support (cut B (f.embed a)) y→∃ c,(cutMap f a).embed c=b:=by
        intro b hb
        obtain ⟨c,hc⟩:=H b.val (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b,hb,rfl⟩))
        have lt:A.lt c a:=(f.exact _ _).mp (hc ▸ b.property)
        exact ⟨⟨c,lt⟩,Subtype.ext hc⟩
      obtain ⟨z,hz⟩:=((fiberSpec h).support.range (cutMap f a) y).mpr r
      exact ⟨⟨a,z⟩,by change @PSigma.mk B.Carrier (fun b=>(fiber D B b).Carrier) (f.embed a) _ = @PSigma.mk B.Carrier (fun b=>(fiber D B b).Carrier) (f.embed a) y;rw [hz]⟩

theorem preserves {D:OrderFunctor.{u}}(h:DilatorSpec D):WellOrderPreservation (functor D):=by
  constructor
  intro A w
  apply RelationalOrder.indexedSum_wf w
  intro x
  exact (fiberSpec h).preserves.wf (cut A x) (InvImage.wf Subtype.val w)

def spec {D:OrderFunctor.{u}}(h:DilatorSpec D):DilatorSpec (functor D):=
  ⟨support h,preserves h⟩

def markerPoint (D:OrderFunctor.{u})(A:RelationalOrder.{u})(x:A.Carrier):
    (object D A).Carrier:=⟨x,⟨⟨false⟩,⟨()⟩⟩⟩

def marker (D:OrderFunctor.{u}):FunctorEmbedding OrderFunctor.idFunctor (functor D) where
  component A:={
    embed:=markerPoint D A
    injective:=fun _ _ h=>congrArg PSigma.fst h
    exact:=by
      intro x y
      constructor
      · intro h
        cases h with
        | left _ _ h=>exact h
        | right _ h=>exact False.elim ((fiber D A x).irrefl _ h)
      · exact fun h=>.left _ _ h}
  natural:=by
    intros
    rfl

theorem supportBelow {D:OrderFunctor.{u}}(h:DilatorSpec D)(A:RelationalOrder.{u})
    (y:(object D A).Carrier)(x:A.Carrier):
    (∀ a,a∈supportList h A y→A.lt a x)↔A.lt y.1 x:=by
  constructor
  · exact fun H=>H y.1 (List.mem_cons_self ..)
  · intro H a ha
    rcases List.mem_cons.mp ha with e|ha
    · exact e ▸ H
    · obtain ⟨b,_,e⟩:=List.mem_map.mp ha
      exact e ▸ A.trans _ _ _ b.property H

theorem markerCut (D:OrderFunctor.{u})(A:RelationalOrder.{u})
    (z:(object D A).Carrier)(x:A.Carrier):
    (object D A).lt z (markerPoint D A x)↔A.lt z.1 x:=by
  rcases z with ⟨i,⟨⟨b⟩,v⟩⟩
  constructor
  · intro h
    cases h with
    | left _ _ h=>exact h
    | right _ h=>
      cases h with
      | left _ _ ht=>exact False.elim (Bool.noConfusion ht.2)
      | right _ ht=>exact False.elim ht
  · intro h
    exact .left _ _ h

theorem normal {D:OrderFunctor.{u}}(h:DilatorSpec D):
    NormalSupportCut (functor D) (support h) (marker D) where
  exactCut A z x:=(markerCut D A z x).trans (supportBelow h A z x).symm

theorem initial {D:OrderFunctor.{u}}(h:DilatorSpec D):
    InitialEmbeddingPreservation (functor D):=(normal h).initialPreservation

/-- The complete D(A<x) occurs literally in the x fibre.
For A=X+1 and its final point this recovers D(X). -/
def embedFiber (D:OrderFunctor.{u})(A:RelationalOrder.{u})(x:A.Carrier):
    RelationalEmbedding (D.obj (cut A x)) (object D A) where
  embed y:=⟨x,⟨⟨true⟩,y⟩⟩
  injective:=by
    intro y z h
    have i := eq_of_heq (PSigma.mk.inj h).2
    exact eq_of_heq (PSigma.mk.inj i).2
  exact:=by
    intro y z
    constructor
    · intro h
      cases h with
      | left _ _ h=>exact False.elim (A.irrefl _ h)
      | right _ h=>
        cases h with
        | left _ _ h=>exact False.elim (Bool.noConfusion h.1)
        | right _ h=>exact h
    · exact fun h=>.right _ (.right _ h)

/-- The nullary value of D is embedded at input 1 of the normal envelope. -/
def embedAtOne (D:OrderFunctor.{u}):
    RelationalEmbedding (D.obj (RelationalOrder.finite 0)) ((functor D).obj RelationalOrder.singleton):=
  (D.map (show RelationalEmbedding (RelationalOrder.finite 0) (cut RelationalOrder.singleton ⟨()⟩) from {
    embed:=fun x=>False.elim (Nat.not_lt_zero _ x.down.isLt)
    injective:=fun x _ _=>False.elim (Nat.not_lt_zero _ x.down.isLt)
    exact:=fun x _=>False.elim (Nat.not_lt_zero _ x.down.isLt)})).comp
  (embedFiber D RelationalOrder.singleton ⟨()⟩)

#print axioms embedAtOne
#print axioms spec
#print axioms normal
#print axioms initial
#print axioms embedFiber
end NormalEnvelope
end OrdinalAnalysis
