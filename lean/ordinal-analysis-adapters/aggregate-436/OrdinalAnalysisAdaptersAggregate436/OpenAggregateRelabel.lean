import OrdinalAnalysisAdaptersAggregate436.OpenAggregateDecision
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis Capability.Operator
universe u

/-- Odd index tags belong to the fixed countable-sum skeleton; only
even tags denote variable input positions. -/
def atoms : Address → List Nat
  | .unit | .expNil => []
  | .left a | .right a => atoms a
  | .product a b | .expCons a b => atoms a ++ atoms b
  | .indexed i a => if i%2=0 then [i/2] else atoms a

def relabel (p : Nat→Nat) : Address→Address
  | .unit=>.unit
  | .expNil=>.expNil
  | .left a=>.left (relabel p a)
  | .right a=>.right (relabel p a)
  | .product a b=>.product (relabel p a) (relabel p b)
  | .expCons a b=>.expCons (relabel p a) (relabel p b)
  | .indexed i a=>if i%2=0 then .indexed (2*p (i/2)) a else .indexed i (relabel p a)

theorem atomsExponent (xs : List Address) : atoms (Address.exponent xs)=xs.flatMap atoms := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>simp [atoms,Address.exponent,ih]

theorem relabelExponent (p : Nat→Nat) (xs : List Address) :
    relabel p (Address.exponent xs)=Address.exponent (xs.map (relabel p)) := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>simp [relabel,Address.exponent,ih]

def Shape.name (k : Nat) : (s : Shape) → (s.functor.{u}.obj (RelationalOrder.finite k)).Carrier → Address
  | .atom,x=>.indexed (2*x.down.val) .unit
  | .zero,x=>Fin.elim0 x.down
  | .one,_=>.unit
  | .add a _b,⟨⟨false⟩,x⟩=>.left (name k a x)
  | .add _a b,⟨⟨true⟩,x⟩=>.right (name k b x)
  | .product a b,x=>.product (name k b x.1) (name k a x.2)
  | .exp a,x=>Address.exponent (x.val.map (name k a))
  | .indexed f,x=>.indexed (2*x.1.down+1) (name k (f x.1.down) x.2)

theorem Shape.nameSupport (s : Shape) (k : Nat) (x : (s.functor.{u}.obj (RelationalOrder.finite k)).Carrier) :
    atoms (s.name k x)=(s.spec.support.support (RelationalOrder.finite k) x).map (fun a=>a.down.val) := by
  induction s with
  | atom=>simp [Shape.name,Shape.spec,identitySpec,atoms]; rfl
  | zero=>exact Fin.elim0 x.down
  | one=>rfl
  | add a b ia ib=>
    obtain ⟨⟨i⟩,x⟩:=x
    cases i
    · exact ia x
    · exact ib x
  | product a b ia ib=>simp [Shape.name,Shape.spec,productSpec,productSupport,atoms,ia,ib]
  | exp a ia=>
    rw [Shape.name,atomsExponent]
    change List.flatMap atoms (List.map (name k a) x.val)=List.map (fun z=>z.down.val) (x.val.flatMap (a.spec.support.support (RelationalOrder.finite k)))
    generalize x.val=xs
    induction xs with
    | nil=>rfl
    | cons y ys ih=>simp only [List.map_cons,List.flatMap_cons,List.map_append,ia,ih]
  | indexed f ih=>
    obtain ⟨⟨n⟩,x⟩:=x
    simp [Shape.name,atoms]
    exact ih n x


theorem Shape.nameMap (s : Shape) (k l : Nat) (p : Nat→Nat)
    (f : RelationalEmbedding (RelationalOrder.finite.{u} k) (RelationalOrder.finite l))
    (hp : ∀ i : Fin k,(f.embed ⟨i⟩).down.val=p i.val)
    (x : (s.functor.{u}.obj (RelationalOrder.finite k)).Carrier) :
    s.name l ((s.functor.map f).embed x)=relabel p (s.name k x) := by
  induction s with
  | atom=>
    obtain ⟨i⟩:=x
    simp [Shape.name,Shape.functor,relabel,OrderFunctor.idFunctor,hp]
  | zero=>exact Fin.elim0 x.down
  | one=>rfl
  | add a b ia ib=>
    obtain ⟨⟨i⟩,x⟩:=x
    cases i
    · change Address.left (a.name l ((a.functor.map f).embed x))=Address.left (relabel p (a.name k x))
      rw [ia]
    · change Address.right (b.name l ((b.functor.map f).embed x))=Address.right (relabel p (b.name k x))
      rw [ib]
  | product a b ia ib=>
    change Address.product (b.name l ((b.functor.map f).embed x.1)) (a.name l ((a.functor.map f).embed x.2))=_
    rw [ia,ib]
    rfl
  | exp a ia=>
    change Address.exponent ((x.val.map (a.functor.map f).embed).map (a.name l))=
      relabel p (Address.exponent (x.val.map (a.name k)))
    rw [relabelExponent,List.map_map,List.map_map]
    congr 1
    apply List.map_congr_left
    intro y _
    exact ia y
  | indexed g ih=>
    obtain ⟨⟨n⟩,x⟩:=x
    change Address.indexed (2*n+1) ((g n).name l (((g n).functor.map f).embed x))=
      relabel p (Address.indexed (2*n+1) ((g n).name k x))
    simp [relabel,ih]


def OpenRep.functorAddition {k : Nat} {a b : Value} {F G : OrderFunctor.{u}} (X : RelationalOrder.{u})
    (ea : OpenRep k a (F.obj X)) (eb : OpenRep k b (G.obj X)) (ha : a≠.plus) : OpenRep k (.add a b) ((F.binarySum G).obj X) where
  name := fun | ⟨⟨false⟩,x⟩ => .left (ea.name x) | ⟨⟨true⟩,x⟩ => .right (eb.name x)
  injective := by
    rintro ⟨⟨i⟩,x⟩ ⟨⟨j⟩,y⟩ h
    cases i <;> cases j <;> simp [] at h
    · have eq : x=y := ea.injective _ _ h
      subst y; rfl
    · have eq : x=y := eb.injective _ _ h
      subst y; rfl
  valid := by
    rintro ⟨⟨i⟩,x⟩
    cases i
    · exact .left (ea.valid x)
    · exact .right (eb.valid x)
  complete := by
    intro u hu
    cases hu with
    | atom i h => simp at ha
    | left h =>
      obtain ⟨x,hx⟩ := ea.complete _ h
      exact ⟨⟨⟨false⟩,x⟩,congrArg Address.left hx⟩
    | right h =>
      obtain ⟨x,hx⟩ := eb.complete _ h
      exact ⟨⟨⟨true⟩,x⟩,congrArg Address.right hx⟩
  exact := by
    rintro ⟨⟨i⟩,x⟩ ⟨⟨j⟩,y⟩
    cases i <;> cases j
    · change Address.before (.left (ea.name x)) (.left (ea.name y))=true ↔ _
      rw [Address.before,ea.exact]
      constructor
      · exact fun h=>PSigma.Lex.right _ h
      · intro h
        cases h with
        | left _ _ h => exact False.elim (RelationalOrder.two.irrefl _ h)
        | right _ h => exact h
    · constructor
      · intro _
        exact .left _ _ ⟨rfl,rfl⟩
      · intro _; simp [Address.before]
    · constructor
      · intro h
        simp [Address.before] at h
      · intro h
        cases h with
        | left _ _ h => exact False.elim (Bool.noConfusion h.1)
    · change Address.before (.right (eb.name x)) (.right (eb.name y))=true ↔ _
      rw [Address.before,eb.exact]
      constructor
      · exact fun h=>PSigma.Lex.right _ h
      · intro h
        cases h with
        | left _ _ h => exact False.elim (RelationalOrder.two.irrefl _ h)
        | right _ h => exact h

theorem ShapeMeaning.functorRep {v : Value} {s : Shape}
    (h : ShapeMeaning v s) (k : Nat) :
    ∃ R : OpenRep k v (s.functor.{u}.obj (RelationalOrder.finite k)), R.name=s.name k := by
  induction h with
  | atom=>exact ⟨OpenRep.atom k,rfl⟩
  | zero=>exact ⟨OpenRep.zero,rfl⟩
  | one=>exact ⟨OpenRep.one,rfl⟩
  | add ha hb ia ib=>
    obtain ⟨ra,hra⟩:=ia
    obtain ⟨rb,hrb⟩:=ib
    rename_i a b A B
    have hne : a≠Value.plus := by intro e; cases e; cases ha
    refine ⟨OpenRep.functorAddition _ ra rb hne,?_⟩
    funext x
    obtain ⟨⟨i⟩,x⟩:=x
    cases i
    · change Address.left (ra.name x)=Address.left (_)
      rw [hra]
    · change Address.right (rb.name x)=Address.right (_)
      rw [hrb]
  | product _ _ ia ib=>
    obtain ⟨ra,hra⟩:=ia
    obtain ⟨rb,hrb⟩:=ib
    refine ⟨OpenRep.product ra rb,?_⟩
    funext x
    change Address.product (rb.name x.1) (ra.name x.2)=_
    rw [hra,hrb]
    rfl
  | exp _ ia=>
    obtain ⟨ra,hra⟩:=ia
    refine ⟨OpenRep.exponent ra,?_⟩
    funext x
    change Address.exponent (x.val.map ra.name)=_
    rw [hra]
    rfl
  | indexed hr _ ih=>
    let R : ∀ n, _ := fun n=>Classical.choose (ih n)
    have hR : ∀ n,(R n).name=_ := fun n=>Classical.choose_spec (ih n)
    refine ⟨OpenRep.indexed hr R,?_⟩
    funext x
    obtain ⟨⟨n⟩,x⟩:=x
    change Address.indexed (2*n+1) ((R n).name x)=_
    rw [hR]
    rfl

end NativeLongAsk.OrderSemantic.OpenAggregate
