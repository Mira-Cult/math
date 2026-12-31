import OrdinalAnalysis.OperatorClosure
set_option autoImplicit false
open scoped Classical
namespace OrdinalAnalysis
universe u

namespace RelationalEmbedding

/-- Image closed under strict predecessors in the target order. -/
def InitialImage {A B : RelationalOrder.{u}} (E : RelationalEmbedding A B) : Prop :=
  ∀ x y,B.lt y (E.embed x)→∃ z,E.embed z=y

theorem initialComp {A B C : RelationalOrder.{u}} (E : RelationalEmbedding A B) (F : RelationalEmbedding B C)
    (hE : E.InitialImage) (hF : F.InitialImage) : (E.comp F).InitialImage := by
  intro x y h
  obtain ⟨z,rfl⟩:=hF (E.embed x) y h
  obtain ⟨w,rfl⟩:=hE x z ((F.exact _ _).mp h)
  exact ⟨w,rfl⟩

end RelationalEmbedding

namespace RelationalOrder

/-- Reindex a dependent ordered sum using an index embedding and fiber embeddings. -/
def reindexMap {I J : RelationalOrder.{u}} {A : I.Carrier→RelationalOrder.{u}}
    {B : J.Carrier→RelationalOrder.{u}} (e : RelationalEmbedding I J)
    (f : ∀ i,RelationalEmbedding (A i) (B (e.embed i))) :
    RelationalEmbedding (indexedSum I A) (indexedSum J B) where
  embed x:=⟨e.embed x.1,(f x.1).embed x.2⟩
  injective := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    have e' : i=j:=e.injective _ _ (congrArg PSigma.fst h)
    subst j
    have eq : (f i).embed a=(f i).embed b:=eq_of_heq (PSigma.mk.inj h).2
    rw [(f i).injective _ _ eq]
  exact := by
    have pres (a b : (indexedSum I A).Carrier) (h : (indexedSum I A).lt a b) :
        (indexedSum J B).lt ⟨e.embed a.1,(f a.1).embed a.2⟩ ⟨e.embed b.1,(f b.1).embed b.2⟩ := by
      rcases a with ⟨i,a⟩
      rcases b with ⟨j,b⟩
      cases h with
      | left _ _ h => exact .left _ _ ((e.exact _ _).mpr h)
      | right _ h => exact .right _ ((f _).exact _ _ |>.mpr h)
    intro a b
    constructor
    · intro h
      rcases (indexedSum I A).total a b with rfl|h'|h'
      · exact False.elim ((indexedSum J B).irrefl _ h)
      · exact h'
      · exact False.elim ((indexedSum J B).irrefl _ ((indexedSum J B).trans _ _ _ h (pres _ _ h')))
    · exact pres a b

theorem reindexRange {I J : RelationalOrder.{u}} {A : I.Carrier→RelationalOrder.{u}}
    {B : J.Carrier→RelationalOrder.{u}} (e : RelationalEmbedding I J)
    (f : ∀ i,RelationalEmbedding (A i) (B (e.embed i)))
    (onto : ∀ i y,∃ x,(f i).embed x=y) (y : (indexedSum J B).Carrier) :
    (∃ x,(reindexMap e f).embed x=y)↔∃ i,e.embed i=y.1 := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.1,rfl⟩
  · rcases y with ⟨j,y⟩
    rintro ⟨i,he⟩
    change e.embed i=j at he
    subst j
    obtain ⟨x,rfl⟩:=onto i y
    exact ⟨⟨i,x⟩,rfl⟩

theorem reindexInitial {I J : RelationalOrder.{u}} {A : I.Carrier→RelationalOrder.{u}}
    {B : J.Carrier→RelationalOrder.{u}} (e : RelationalEmbedding I J)
    (f : ∀ i,RelationalEmbedding (A i) (B (e.embed i)))
    (he : e.InitialImage) (onto : ∀ i y,∃ x,(f i).embed x=y) :
    (reindexMap e f).InitialImage := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  apply (reindexRange e f onto _).mpr
  cases h with
  | left _ _ h => exact he i j h
  | right _ h => exact ⟨i,rfl⟩

theorem reindexIdInitial {I J : RelationalOrder.{u}} (e : RelationalEmbedding I J)
    (B : J.Carrier→RelationalOrder.{u}) (he : e.InitialImage) :
    (reindexMap (A:=fun i=>B (e.embed i)) (B:=B) e (fun i=>RelationalEmbedding.id (B (e.embed i)))).InitialImage := by
  apply reindexInitial e (fun i=>RelationalEmbedding.id (B (e.embed i))) he
  intro i y
  exact ⟨y,rfl⟩

end RelationalOrder

namespace Capability.Operator.FunctorEmbedding
def ofEq {F G : OrderFunctor.{u}} (h : F=G) : FunctorEmbedding F G :=
  h ▸ FunctorEmbedding.id F

def reindex {I J : RelationalOrder.{u}} {F : I.Carrier→OrderFunctor.{u}}
    {G : J.Carrier→OrderFunctor.{u}} (e : RelationalEmbedding I J)
    (f : ∀ i,FunctorEmbedding (F i) (G (e.embed i))) :
    FunctorEmbedding (OrderFunctor.indexedSum I F) (OrderFunctor.indexedSum J G) where
  component A:=RelationalOrder.reindexMap e (fun i=>(f i).component A)
  natural:=by
    rintro A B h ⟨i,x⟩
    change @PSigma.mk J.Carrier (fun j=>((G j).obj B).Carrier) (e.embed i) (((f i).component B).embed ((F i).map h |>.embed x))=
      @PSigma.mk J.Carrier (fun j=>((G j).obj B).Carrier) (e.embed i) (((G (e.embed i)).map h).embed (((f i).component A).embed x))
    rw [(f i).natural]

def prepend {C F G : OrderFunctor.{u}} (f : FunctorEmbedding F G) : FunctorEmbedding (C.binarySum F) (C.binarySum G) :=
  reindex (RelationalEmbedding.id RelationalOrder.two) (fun i=>by
    rcases i with ⟨b⟩
    cases b
    · exact FunctorEmbedding.id C
    · exact f)

theorem prependInitial {C F G : OrderFunctor.{u}} (f : FunctorEmbedding F G)
    (A : RelationalOrder.{u}) (h : (f.component A).InitialImage) :
    ((prepend (C:=C) f).component A).InitialImage := by
  rintro ⟨⟨i⟩,x⟩ ⟨⟨j⟩,y⟩ hlt
  cases i <;> cases j
  · exact ⟨⟨⟨false⟩,y⟩,rfl⟩
  · cases hlt with
    | left _ _ h' => exact False.elim (Bool.noConfusion h'.1)
  · exact ⟨⟨⟨false⟩,y⟩,rfl⟩
  · cases hlt with
    | left _ _ h' => exact False.elim (Bool.noConfusion h'.1)
    | right _ h' =>
      obtain ⟨z,rfl⟩:=h x y h'
      exact ⟨⟨⟨true⟩,z⟩,rfl⟩

end Capability.Operator.FunctorEmbedding
end OrdinalAnalysis


