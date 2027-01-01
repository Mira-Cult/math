import OrdinalAnalysisAdaptersAggregate436.OpenAggregateFunctor
import OrdinalAnalysisAdaptersAggregate436.AddressCodes
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis
universe u

inductive OpenAdmits (k : Nat) : Value → Address → Prop where
  | atom (i : Nat) : i<k → OpenAdmits k marker (.indexed (2*i) .unit)
  | one : OpenAdmits k .one .unit
  | left {a b : Value} {u : Address} : OpenAdmits k a u → OpenAdmits k (.add a b) (.left u)
  | right {a b : Value} {u : Address} : OpenAdmits k b u → OpenAdmits k (.add a b) (.right u)
  | product {a b : Value} {u v : Address} :
      OpenAdmits k b u → OpenAdmits k a v → OpenAdmits k (.product a b) (.product u v)
  | exponent {a : Value} {xs : List Address} :
      (∀ x∈xs, OpenAdmits k a x) → xs.Pairwise (fun x y=>Address.before x y=false) →
      OpenAdmits k (.exp a) (Address.exponent xs)
  | indexed {f v : Value} {n : Nat} {a : Address} :
      Apply f (numeral n) v → OpenAdmits k v a → OpenAdmits k (.indexed f) (.indexed (2*n+1) a)

/-- An exact address representation uses the same mathematical
carrier and comparison as the actual order meaning. -/
structure OpenRep (k : Nat) (v : Value) (A : RelationalOrder.{u}) where
  name : A.Carrier → Address
  injective : ∀ a b, name a=name b → a=b
  valid : ∀ a, OpenAdmits k v (name a)
  complete : ∀ u, OpenAdmits k v u → ∃ a, name a=u
  exact : ∀ a b, Address.before (name a) (name b)=true ↔ A.lt a b

variable {k : Nat}

theorem OpenRep.reflect {v : Value} {A : RelationalOrder.{u}} (e : OpenRep k v A)
    (x y : A.Carrier) : Address.before (e.name x) (e.name y)=false ↔ ¬ A.lt x y := by
  cases h : Address.before (e.name x) (e.name y) <;> simp_all [← e.exact]

theorem listNameInj {v : Value} {A : RelationalOrder.{u}} (e : OpenRep k v A)
    {xs ys : List A.Carrier} (h : xs.map e.name=ys.map e.name) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      simp at h
      rw [e.injective _ _ h.1,ih h.2]

theorem listBeforeExact {v : Value} {A : RelationalOrder.{u}} (e : OpenRep k v A)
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

theorem OpenRep.listComplete {v : Value} {A : RelationalOrder.{u}} (e : OpenRep k v A)
    (xs : List Address) (h : ∀ x∈xs, OpenAdmits k v x) :
    ∃ ys : List A.Carrier, ys.map e.name=xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨a,ha⟩ := e.complete x (h x (by simp))
    obtain ⟨as,has⟩ := ih (fun a ha=>h a (List.mem_cons_of_mem _ ha))
    exact ⟨a::as,by simp [ha,has]⟩

def OpenRep.product {a b : Value} {A B : RelationalOrder.{u}}
    (ea : OpenRep k a A) (eb : OpenRep k b B) : OpenRep k (.product a b) (RelationalOrder.multiplication A B) where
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

def OpenRep.exponent {a : Value} {A : RelationalOrder.{u}} (e : OpenRep k a A) :
    OpenRep k (.exp a) A.exponentWords where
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

def OpenRep.indexed {f : Value} {V : Nat→Value} {A : Nat→RelationalOrder.{u}}
    (run : ∀ n, Apply f (numeral n) (V n)) (e : ∀ n, OpenRep k (V n) (A n)) :
    OpenRep k (.indexed f) (RelationalOrder.indexedSum RelationalOrder.natural (fun i=>A i.down)) where
  name x := .indexed (2*x.1.down+1) ((e x.1.down).name x.2)
  injective := by
    rintro ⟨⟨n⟩,a⟩ ⟨⟨m⟩,b⟩ h
    have eq := Address.indexed.inj h
    have em : n=m := by have h := eq.1; change 2*n+1=2*m+1 at h; omega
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
      exact ⟨⟨⟨n⟩,x⟩,congrArg (Address.indexed (2*n+1)) hx⟩
  exact := by
    rintro ⟨⟨n⟩,a⟩ ⟨⟨m⟩,b⟩
    change Address.before (.indexed (2*n+1) ((e n).name a)) (.indexed (2*m+1) ((e m).name b))=true ↔ _
    simp only [Address.before,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro (h|⟨he,h⟩)
      · exact .left _ _ (by change n<m; omega)
      · have he' : n=m := by omega
        subst m
        exact .right _ ((e n).exact _ _ |>.mp h)
    · intro h
      cases h with
      | left _ _ h => exact .inl (by change n<m at h; omega)
      | right _ h => exact .inr ⟨rfl,((e n).exact _ _).mpr h⟩

def addName {a b : Value} {A B : RelationalOrder.{u}}
    (ea : OpenRep k a A) (eb : OpenRep k b B) : (RelationalOrder.addition A B).Carrier → Address
  | ⟨⟨false⟩,x⟩ => .left (ea.name x)
  | ⟨⟨true⟩,x⟩ => .right (eb.name x)

def OpenRep.addition {a b : Value} {A B : RelationalOrder.{u}}
    (ea : OpenRep k a A) (eb : OpenRep k b B) (ha : a≠.plus) : OpenRep k (.add a b) (RelationalOrder.addition A B) where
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

def OpenRep.zero : OpenRep k .zero (RelationalOrder.finite 0) where
  name x := Fin.elim0 x.down
  injective a _ _ := Fin.elim0 a.down
  valid a := Fin.elim0 a.down
  complete _ h := by cases h
  exact a _ := Fin.elim0 a.down

def OpenRep.one : OpenRep k .one RelationalOrder.singleton where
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



def OpenRep.atom (k : Nat) : OpenRep k marker (RelationalOrder.finite k) where
  name x := .indexed (2*x.down.val) .unit
  injective := by
    intro ⟨a⟩ ⟨b⟩ h
    have e := (Address.indexed.inj h).1
    change 2*a.val=2*b.val at e
    congr 1
    exact Fin.ext (by omega)
  valid x := .atom _ x.down.isLt
  complete a h := by
    cases h with
    | atom i hi => exact ⟨⟨⟨i,hi⟩⟩,rfl⟩
    | left h => cases h
    | right h => cases h
  exact := by
    intro ⟨a⟩ ⟨b⟩
    change Address.before (.indexed (2*a.val) .unit) (.indexed (2*b.val) .unit)=true ↔ a.val<b.val
    simp [Address.before]

/-- Semantic order coordinates are exactly the numeric address grammar,
with even index tags reserved for occurrences of the supplied parameter. -/
theorem ShapeMeaning.openRepExists {v : Value} {s : Shape}
    (h : ShapeMeaning v s) (k : Nat) : Nonempty (OpenRep k v (s.order (RelationalOrder.finite k))) := by
  induction h with
  | atom => exact ⟨OpenRep.atom k⟩
  | zero => exact ⟨OpenRep.zero⟩
  | one => exact ⟨OpenRep.one⟩
  | add ha hb ia ib => exact ⟨OpenRep.addition (Classical.choice ia) (Classical.choice ib) (by intro e; cases e; cases ha)⟩
  | product _ _ ia ib => exact ⟨OpenRep.product (Classical.choice ia) (Classical.choice ib)⟩
  | exp _ ia => exact ⟨OpenRep.exponent (Classical.choice ia)⟩
  | indexed hr _ ih => exact ⟨OpenRep.indexed hr (fun n=>Classical.choice (ih n))⟩

end NativeLongAsk.OrderSemantic.OpenAggregate
