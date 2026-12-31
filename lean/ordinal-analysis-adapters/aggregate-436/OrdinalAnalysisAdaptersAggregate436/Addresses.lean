import OrdinalAnalysisAdaptersAggregate436.Evaluator
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis

/-- Finite structural positions. There is no evaluator transcript,
program identifier or ordinal-valued oracle in this syntax. -/
inductive Address where
  | unit
  | left (a : Address)
  | right (a : Address)
  | product (primary secondary : Address)
  | expNil
  | expCons (head tail : Address)
  | indexed (n : Nat) (a : Address)
  deriving DecidableEq,Repr

def Address.before : Address → Address → Bool
  | .unit,.unit => false
  | .left a,.left b => before a b
  | .left _,.right _ => true
  | .right _,.left _ => false
  | .right a,.right b => before a b
  | .product a b,.product c d => before a c || (decide (a=c) && before b d)
  | .expNil,.expCons _ _ => true
  | .expCons a as,.expCons b bs => before a b || (decide (a=b) && before as bs)
  | .indexed n a,.indexed m b => decide (n<m) || (decide (n=m) && before a b)
  | _,_ => false
termination_by a b => sizeOf a+sizeOf b
decreasing_by all_goals simp_wf; omega

def Address.exponent : List Address → Address
  | [] => .expNil
  | a::as => .expCons a (exponent as)

theorem Address.exponentInj {xs ys : List Address} (h : Address.exponent xs=Address.exponent ys) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [Address.exponent]
  | cons a xs ih =>
    cases ys with
    | nil => simp [Address.exponent] at h
    | cons b ys =>
      simp [Address.exponent] at h
      rw [h.1,ih h.2]

/-- Actual admissibility for a constructor value. Indexed positions
require the actual numerical application witness; comparison above
does not use this relation or execute the operator. -/
inductive Admits : Value → Address → Prop where
  | one : Admits .one .unit
  | left {a b : Value} {u : Address} : Admits a u → Admits (.add a b) (.left u)
  | right {a b : Value} {u : Address} : Admits b u → Admits (.add a b) (.right u)
  | product {a b : Value} {u v : Address} :
      Admits b u → Admits a v → Admits (.product a b) (.product u v)
  | exponent {a : Value} {xs : List Address} :
      (∀ x∈xs, Admits a x) → xs.Pairwise (fun x y=>Address.before x y=false) →
      Admits (.exp a) (Address.exponent xs)
  | indexed {f v : Value} {n : Nat} {a : Address} :
      Apply f (numeral n) v → Admits v a → Admits (.indexed f) (.indexed n a)

/-- An exact address representation uses the same mathematical
carrier and comparison as the actual order meaning. -/
structure AddressRep (v : Value) (A : RelationalOrder.{0}) where
  name : A.Carrier → Address
  injective : ∀ a b, name a=name b → a=b
  valid : ∀ a, Admits v (name a)
  complete : ∀ u, Admits v u → ∃ a, name a=u
  exact : ∀ a b, Address.before (name a) (name b)=true ↔ A.lt a b

theorem AddressRep.reflect {v : Value} {A : RelationalOrder.{0}} (e : AddressRep v A)
    (x y : A.Carrier) : Address.before (e.name x) (e.name y)=false ↔ ¬ A.lt x y := by
  cases h : Address.before (e.name x) (e.name y) <;> simp_all [← e.exact]

theorem listNameInj {v : Value} {A : RelationalOrder.{0}} (e : AddressRep v A)
    {xs ys : List A.Carrier} (h : xs.map e.name=ys.map e.name) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      simp at h
      rw [e.injective _ _ h.1,ih h.2]

theorem listBeforeExact {v : Value} {A : RelationalOrder.{0}} (e : AddressRep v A)
    (xs ys : List A.Carrier) :
    Address.before (Address.exponent (xs.map e.name)) (Address.exponent (ys.map e.name))=true ↔ List.Lex A.lt xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [Address.exponent,Address.before]
  | cons a xs ih =>
    cases ys with
    | nil => simp [Address.exponent,Address.before]
    | cons b ys =>
      simp only [List.map_cons,Address.exponent,Address.before,Bool.or_eq_true,Bool.and_eq_true,
        decide_eq_true_eq,e.exact,ih]
      constructor
      · rintro (h|⟨he,h⟩)
        · exact .rel h
        · have eq := e.injective _ _ he
          subst b
          exact .cons h
      · intro h
        cases h with
        | rel h => exact .inl h
        | cons h => exact .inr ⟨rfl,h⟩

theorem AddressRep.listComplete {v : Value} {A : RelationalOrder.{0}} (e : AddressRep v A)
    (xs : List Address) (h : ∀ x∈xs, Admits v x) :
    ∃ ys : List A.Carrier, ys.map e.name=xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨a,ha⟩ := e.complete x (h x (by simp))
    obtain ⟨as,has⟩ := ih (fun a ha=>h a (List.mem_cons_of_mem _ ha))
    exact ⟨a::as,by simp [ha,has]⟩

def AddressRep.product {a b : Value} {A B : RelationalOrder.{0}}
    (ea : AddressRep a A) (eb : AddressRep b B) : AddressRep (.product a b) (RelationalOrder.multiplication A B) where
  name x := .product (eb.name x.1) (ea.name x.2)
  injective := by
    rintro ⟨p,q⟩ ⟨r,s⟩ h
    have e := Address.product.inj h
    exact Prod.ext (eb.injective _ _ e.1) (ea.injective _ _ e.2)
  valid x := .product (eb.valid x.1) (ea.valid x.2)
  complete := by
    intro u h
    cases h with
    | product hb ha =>
      obtain ⟨x,hx⟩ := eb.complete _ hb
      obtain ⟨y,hy⟩ := ea.complete _ ha
      exact ⟨(x,y),by rw [hx,hy]⟩
  exact := by
    rintro ⟨p,q⟩ ⟨r,s⟩
    change Address.before (.product (eb.name p) (ea.name q)) (.product (eb.name r) (ea.name s)) = true ↔
      Prod.Lex B.lt A.lt (p,q) (r,s)
    simp only [Address.before,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ea.exact,eb.exact,Prod.lex_def]
    constructor
    · rintro (h|⟨e,h⟩)
      · exact .inl h
      · exact .inr ⟨eb.injective _ _ e,h⟩
    · rintro (h|⟨rfl,h⟩)
      · exact .inl h
      · exact .inr ⟨rfl,h⟩

def AddressRep.exponent {a : Value} {A : RelationalOrder.{0}} (e : AddressRep a A) :
    AddressRep (.exp a) A.exponentWords where
  name x := Address.exponent (x.val.map e.name)
  injective _ _ h := Subtype.ext (listNameInj e (Address.exponentInj h))
  valid x := .exponent
    (fun u hu=>by
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hu
      exact e.valid b)
    (List.pairwise_map.mpr (x.property.imp (fun h=>(e.reflect _ _).mpr h)))
  complete := by
    intro u hu
    cases hu with
    | exponent hv hs =>
      obtain ⟨ys,hy⟩ := e.listComplete _ hv
      have hsort : ys.Pairwise (fun a b=>¬ A.lt a b) := by
        rw [←hy] at hs
        exact (List.pairwise_map.mp hs).imp (fun h=>(e.reflect _ _).mp h)
      exact ⟨⟨ys,hsort⟩,congrArg Address.exponent hy⟩
  exact x y := listBeforeExact e x.val y.val

def AddressRep.indexed {f : Value} {V : Nat→Value} {A : Nat→RelationalOrder.{0}}
    (run : ∀ n, Apply f (numeral n) (V n)) (e : ∀ n, AddressRep (V n) (A n)) :
    AddressRep (.indexed f) (RelationalOrder.indexedSum RelationalOrder.natural (fun i=>A i.down)) where
  name x := .indexed x.1.down ((e x.1.down).name x.2)
  injective := by
    rintro ⟨⟨n⟩,a⟩ ⟨⟨m⟩,b⟩ h
    have eq := Address.indexed.inj h
    have em : n=m := eq.1
    subst m
    have h' : a=b := (e n).injective _ _ eq.2
    subst b
    rfl
  valid x := .indexed (run x.1.down) ((e x.1.down).valid x.2)
  complete := by
    intro u hu
    cases hu with
    | @indexed _ v n a hrun ha =>
      have eq := Run.unique hrun (run n)
      subst v
      obtain ⟨x,hx⟩ := (e n).complete _ ha
      exact ⟨⟨⟨n⟩,x⟩,congrArg (Address.indexed n) hx⟩
  exact := by
    rintro ⟨⟨n⟩,a⟩ ⟨⟨m⟩,b⟩
    change Address.before (.indexed n ((e n).name a)) (.indexed m ((e m).name b))=true ↔ _
    simp only [Address.before,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro (h|⟨rfl,h⟩)
      · exact .left _ _ h
      · exact .right _ ((e n).exact _ _ |>.mp h)
    · intro h
      cases h with
      | left _ _ h => exact .inl h
      | right _ h => exact .inr ⟨rfl,((e n).exact _ _).mpr h⟩

def addName {a b : Value} {A B : RelationalOrder.{0}}
    (ea : AddressRep a A) (eb : AddressRep b B) : (RelationalOrder.addition A B).Carrier → Address
  | ⟨⟨false⟩,x⟩ => .left (ea.name x)
  | ⟨⟨true⟩,x⟩ => .right (eb.name x)

def AddressRep.addition {a b : Value} {A B : RelationalOrder.{0}}
    (ea : AddressRep a A) (eb : AddressRep b B) : AddressRep (.add a b) (RelationalOrder.addition A B) where
  name := addName ea eb
  injective := by
    rintro ⟨⟨i⟩,x⟩ ⟨⟨j⟩,y⟩ h
    cases i <;> cases j <;> simp [addName] at h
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
      · intro _; simp [addName,Address.before]
    · constructor
      · intro h
        simp [addName,Address.before] at h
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

def AddressRep.zero : AddressRep .zero (RelationalOrder.finite 0) where
  name x := Fin.elim0 x.down
  injective a _ _ := Fin.elim0 a.down
  valid a := Fin.elim0 a.down
  complete _ h := by cases h
  exact a _ := Fin.elim0 a.down

def AddressRep.one : AddressRep .one RelationalOrder.singleton where
  name _ := .unit
  injective a b _ := by
    cases a; cases b; rfl
  valid _ := .one
  complete u h := by
    cases h
    exact ⟨⟨()⟩,rfl⟩
  exact a b := by
    constructor
    · intro h; simp [Address.before] at h
    · intro h; contradiction

theorem Meaning.addressRep {v : Value} {A : RelationalOrder.{0}} (h : Meaning v A) :
    Nonempty (AddressRep v A) := by
  induction h with
  | zero => exact ⟨AddressRep.zero⟩
  | one => exact ⟨AddressRep.one⟩
  | add _ _ ea eb => exact ⟨AddressRep.addition (Classical.choice ea) (Classical.choice eb)⟩
  | product _ _ ea eb => exact ⟨AddressRep.product (Classical.choice ea) (Classical.choice eb)⟩
  | exp _ e => exact ⟨AddressRep.exponent (Classical.choice e)⟩
  | indexed hr _ e => exact ⟨AddressRep.indexed hr (fun n=>Classical.choice (e n))⟩

def AddressRep.order {v : Value} {A : RelationalOrder.{0}} (e : AddressRep v A) : RelationalOrder.{0} where
  Carrier := {a : Address // Admits v a}
  lt x y := Address.before x.val y.val=true
  irrefl := by
    intro x h
    obtain ⟨a,ha⟩ := e.complete x.val x.property
    rw [←ha] at h
    exact A.irrefl a ((e.exact a a).mp h)
  trans := by
    intro x y z h k
    obtain ⟨a,ha⟩ := e.complete x.val x.property
    obtain ⟨b,hb⟩ := e.complete y.val y.property
    obtain ⟨c,hc⟩ := e.complete z.val z.property
    rw [←ha,←hb] at h
    rw [←hb,←hc] at k
    rw [←ha,←hc]
    exact (e.exact a c).mpr (A.trans _ _ _ ((e.exact a b).mp h) ((e.exact b c).mp k))
  total := by
    intro x y
    obtain ⟨a,ha⟩ := e.complete x.val x.property
    obtain ⟨b,hb⟩ := e.complete y.val y.property
    rcases A.total a b with rfl|h|h
    · exact .inl (Subtype.ext (ha.symm.trans hb))
    · exact .inr (.inl (by rw [←ha,←hb]; exact (e.exact a b).mpr h))
    · exact .inr (.inr (by rw [←hb,←ha]; exact (e.exact b a).mpr h))

def AddressRep.embedding {v : Value} {A : RelationalOrder.{0}} (e : AddressRep v A) :
    RelationalEmbedding A e.order where
  embed x := ⟨e.name x,e.valid x⟩
  injective _ _ h := e.injective _ _ (congrArg Subtype.val h)
  exact a b := e.exact a b

theorem AddressRep.surjective {v : Value} {A : RelationalOrder.{0}} (e : AddressRep v A) :
    ∀ y : e.order.Carrier, ∃ x, e.embedding.embed x=y := by
  intro y
  obtain ⟨x,hx⟩ := e.complete y.val y.property
  exact ⟨x,Subtype.ext hx⟩

noncomputable def AddressRep.inverse {v : Value} {A : RelationalOrder.{0}} (e : AddressRep v A) :
    e.order.Carrier → A.Carrier := fun y=>Classical.choose (e.surjective y)

theorem AddressRep.inverseSpec {v : Value} {A : RelationalOrder.{0}} (e : AddressRep v A)
    (y : e.order.Carrier) : e.embedding.embed (e.inverse y)=y :=
  Classical.choose_spec (e.surjective y)

theorem AddressRep.wf {v : Value} {A : RelationalOrder.{0}} (e : AddressRep v A)
    (hA : WellFounded A.lt) : WellFounded e.order.lt := by
  apply Subrelation.wf (r:=InvImage A.lt e.inverse) ?_ (InvImage.wf _ hA)
  intro a b h
  change A.lt (e.inverse a) (e.inverse b)
  apply (e.embedding.exact _ _).mp
  simpa [e.inverseSpec] using h

#print axioms AddressRep.surjective
#print axioms AddressRep.wf
#print axioms Meaning.addressRep
#print axioms AddressRep.product
#print axioms AddressRep.exponent
#print axioms AddressRep.indexed
#print axioms listBeforeExact
end NativeLongAsk.OrderSemantic