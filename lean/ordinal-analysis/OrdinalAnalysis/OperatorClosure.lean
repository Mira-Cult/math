import OrdinalAnalysis.Operators

/-!
Closure of the finite-support operator category under composition and well-ordered
sums. The underlying orders, maps, supports and exact image conditions are explicit.
No ordinal calibration principle is assumed.
-/
set_option autoImplicit false
namespace OrdinalAnalysis
universe u

theorem RelationalEmbedding.extensional {A B : RelationalOrder.{u}}
    {f g : RelationalEmbedding A B} (h : ∀ x, f.embed x = g.embed x) : f = g := by
  cases f with
  | mk f fi fe =>
    cases g with
    | mk g gi ge =>
      have e : f = g := funext h
      subst g
      rfl

namespace OrderFunctor

def compose (F G : OrderFunctor.{u}) : OrderFunctor.{u} where
  obj A := F.obj (G.obj A)
  map f := F.map (G.map f)
  identity := by
    intro A x
    have h : G.map (RelationalEmbedding.id A) = RelationalEmbedding.id (G.obj A) :=
      RelationalEmbedding.extensional (G.identity A)
    rw [h]
    exact F.identity (G.obj A) x
  composition := by
    intro A B C f g x
    have h : G.map (RelationalEmbedding.comp f g) =
        RelationalEmbedding.comp (G.map f) (G.map g) :=
      RelationalEmbedding.extensional (G.composition f g)
    rw [h]
    exact F.composition (G.map f) (G.map g) x

end OrderFunctor

namespace Capability.Operator

def FiniteSupport.compose {F G : OrderFunctor.{u}} (hF : FiniteSupport F)
    (hG : FiniteSupport G) : FiniteSupport (F.compose G) where
  support A x := (hF.support (G.obj A) x).flatMap (hG.support A)
  natural := by
    intro A B f x b
    change b ∈ (hF.support (G.obj B) ((F.map (G.map f)).embed x)).flatMap
      (hG.support B) ↔ _
    simp only [List.mem_flatMap]
    constructor
    · rintro ⟨v, hv, hb⟩
      obtain ⟨u, hu, rfl⟩ := (hF.natural (G.map f) x v).mp hv
      obtain ⟨a, ha, e⟩ := (hG.natural f u b).mp hb
      exact ⟨a, ⟨u, hu, ha⟩, e⟩
    · rintro ⟨a, ⟨u, hu, ha⟩, e⟩
      exact ⟨(G.map f).embed u,
        (hF.natural (G.map f) x _).mpr ⟨u, hu, rfl⟩,
        (hG.natural f u b).mpr ⟨a, ha, e⟩⟩
  range := by
    intro A B f y
    change (F.obj (G.obj B)).Carrier at y
    change (∃ x, (F.map (G.map f)).embed x = y) ↔ _
    rw [hF.range]
    constructor
    · intro h b hb
      obtain ⟨u, hu, hb'⟩ := List.mem_flatMap.mp hb
      exact (hG.range f u).mp (h u hu) b hb'
    · intro h u hu
      apply (hG.range f u).mpr
      intro b hb
      exact h b (List.mem_flatMap.mpr ⟨u, hu, hb⟩)

theorem WellOrderPreservation.compose {F G : OrderFunctor.{u}}
    (hF : WellOrderPreservation F) (hG : WellOrderPreservation G) :
    WellOrderPreservation (F.compose G) :=
  ⟨fun A h => hF.wf (G.obj A) (hG.wf A h)⟩

def DilatorSpec.compose {F G : OrderFunctor.{u}} (hF : DilatorSpec F)
    (hG : DilatorSpec G) : DilatorSpec (F.compose G) :=
  ⟨hF.support.compose hG.support, hF.preserves.compose hG.preserves⟩

end Capability.Operator
namespace RelationalOrder

/-- Lexicographic indexed sum; each summand is convex and the indices
    precede the local positions in comparisons. -/
def indexedSum (I : RelationalOrder.{u}) (A : I.Carrier → RelationalOrder.{u}) :
    RelationalOrder.{u} where
  Carrier := PSigma fun i => (A i).Carrier
  lt := PSigma.Lex I.lt (fun i => (A i).lt)
  irrefl := by
    rintro ⟨i, a⟩ h
    cases h with
    | left _ _ h => exact I.irrefl _ h
    | right _ h => exact (A i).irrefl _ h
  trans := by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, c⟩ h h'
    cases h with
    | left _ _ h =>
      cases h' with
      | left _ _ h' => exact .left _ _ (I.trans _ _ _ h h')
      | right _ h' => exact .left _ _ h
    | right _ h =>
      cases h' with
      | left _ _ h' => exact .left _ _ h'
      | right _ h' => exact .right _ ((A i).trans _ _ _ h h')
  total := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    rcases I.total i j with rfl | h | h
    · rcases (A i).total a b with rfl | h | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (.right _ h))
      · exact Or.inr (Or.inr (.right _ h))
    · exact Or.inr (Or.inl (.left _ _ h))
    · exact Or.inr (Or.inr (.left _ _ h))

theorem indexedSum_wf {I : RelationalOrder.{u}}
    {A : I.Carrier → RelationalOrder.{u}}
    (hI : WellFounded I.lt) (hA : ∀ i, WellFounded (A i).lt) :
    WellFounded (indexedSum I A).lt :=
  ⟨fun ⟨i, x⟩ => PSigma.lexAccessible (hI.apply i) hA x⟩

def indexedMap {I : RelationalOrder.{u}} {A B : I.Carrier → RelationalOrder.{u}}
    (f : ∀ i, RelationalEmbedding (A i) (B i)) :
    RelationalEmbedding (indexedSum I A) (indexedSum I B) where
  embed x := ⟨x.1, (f x.1).embed x.2⟩
  injective := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have e : i = j := congrArg PSigma.fst h
    subst j
    have e' : (f i).embed a = (f i).embed b := by
      exact eq_of_heq (PSigma.mk.inj h).2
    rw [(f i).injective a b e']
  exact := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    constructor
    · intro h
      cases h with
      | left _ _ h => exact .left _ _ h
      | right _ h => exact .right _ ((f _).exact _ _ |>.mp h)
    · intro h
      cases h with
      | left _ _ h => exact .left _ _ h
      | right _ h => exact .right _ ((f _).exact _ _ |>.mpr h)

end RelationalOrder

namespace OrderFunctor

def indexedSum (I : RelationalOrder.{u}) (F : I.Carrier → OrderFunctor.{u}) :
    OrderFunctor.{u} where
  obj A := RelationalOrder.indexedSum I (fun i => (F i).obj A)
  map f := RelationalOrder.indexedMap (fun i => (F i).map f)
  identity := by
    rintro A ⟨i, x⟩
    change @PSigma.mk I.Carrier (fun j => ((F j).obj A).Carrier) i (((F i).map (RelationalEmbedding.id A)).embed x) = _
    rw [(F i).identity A]
  composition := by
    intro A B C f g x
    rcases x with ⟨i, x⟩
    change @PSigma.mk I.Carrier (fun j => ((F j).obj C).Carrier) i (((F i).map (RelationalEmbedding.comp f g)).embed x) =
      @PSigma.mk I.Carrier (fun j => ((F j).obj C).Carrier) i (((F i).map g).embed (((F i).map f).embed x))
    rw [(F i).composition f g]

end OrderFunctor

namespace Capability.Operator

def FiniteSupport.indexedSum {I : RelationalOrder.{u}}
    {F : I.Carrier → OrderFunctor.{u}} (h : ∀ i, FiniteSupport (F i)) :
    FiniteSupport (OrderFunctor.indexedSum I F) where
  support A x := (h x.1).support A x.2
  natural := by
    rintro A B f ⟨i, x⟩ b
    exact (h i).natural f x b
  range := by
    rintro A B f ⟨i, y⟩
    constructor
    · rintro ⟨⟨j, x⟩, e⟩
      have hi : j = i := congrArg PSigma.fst e
      subst j
      have he : ((F i).map f).embed x = y := by
        exact eq_of_heq (PSigma.mk.inj e).2
      exact ((h i).range f y).mp ⟨x, he⟩
    · intro e
      obtain ⟨x, hx⟩ := ((h i).range f y).mpr e
      refine ⟨⟨i, x⟩, ?_⟩
      change @PSigma.mk I.Carrier (fun j => ((F j).obj B).Carrier) i (((F i).map f).embed x) = PSigma.mk i y
      rw [hx]

theorem WellOrderPreservation.indexedSum {I : RelationalOrder.{u}}
    {F : I.Carrier → OrderFunctor.{u}} (hI : WellFounded I.lt)
    (h : ∀ i, WellOrderPreservation (F i)) :
    WellOrderPreservation (OrderFunctor.indexedSum I F) :=
  ⟨fun A hA => RelationalOrder.indexedSum_wf hI (fun i => (h i).wf A hA)⟩

def DilatorSpec.indexedSum {I : RelationalOrder.{u}}
    {F : I.Carrier → OrderFunctor.{u}} (hI : WellFounded I.lt)
    (h : ∀ i, DilatorSpec (F i)) :
    DilatorSpec (OrderFunctor.indexedSum I F) :=
  ⟨FiniteSupport.indexedSum (fun i => (h i).support),
    WellOrderPreservation.indexedSum hI (fun i => (h i).preserves)⟩

end Capability.Operator

namespace Capability.Operator

/-- Horizontal composition of natural embeddings, in the order that
sends the outer operator first and transports the inner argument second. -/
def FunctorEmbedding.horizontal {F G H K : OrderFunctor.{u}}
    (e : FunctorEmbedding F G) (d : FunctorEmbedding H K) :
    FunctorEmbedding (F.compose H) (G.compose K) where
  component A := RelationalEmbedding.comp (e.component (H.obj A)) (G.map (d.component A))
  natural := by
    intro A B f x
    change (F.obj (H.obj A)).Carrier at x
    change (G.map (d.component B)).embed ((e.component (H.obj B)).embed
      ((F.map (H.map f)).embed x)) =
      (G.map (K.map f)).embed ((G.map (d.component A)).embed ((e.component (H.obj A)).embed x))
    rw [e.natural]
    rw [← G.composition, ← G.composition]
    have e' : RelationalEmbedding.comp (H.map f) (d.component B) =
        RelationalEmbedding.comp (d.component A) (K.map f) :=
      RelationalEmbedding.extensional (d.natural f)
    rw [e']

theorem FunctorEmbedding.horizontal_id (F H : OrderFunctor.{u})
    (A : RelationalOrder.{u}) (x : (F.obj (H.obj A)).Carrier) :
    ((FunctorEmbedding.horizontal (FunctorEmbedding.id F) (FunctorEmbedding.id H)).component A).embed x = x := by
  exact F.identity (H.obj A) x

theorem FunctorEmbedding.horizontal_comp {F G H K J L : OrderFunctor.{u}}
    (e : FunctorEmbedding F G) (e' : FunctorEmbedding G J)
    (d : FunctorEmbedding H K) (d' : FunctorEmbedding K L)
    (A : RelationalOrder.{u}) (x : (F.obj (H.obj A)).Carrier) :
    ((FunctorEmbedding.horizontal (FunctorEmbedding.comp e e') (FunctorEmbedding.comp d d')).component A).embed x =
      ((FunctorEmbedding.horizontal e' d').component A).embed
        (((FunctorEmbedding.horizontal e d).component A).embed x) := by
  change (J.map (RelationalEmbedding.comp (d.component A) (d'.component A))).embed
    ((e'.component (H.obj A)).embed ((e.component (H.obj A)).embed x)) =
      (J.map (d'.component A)).embed ((e'.component (K.obj A)).embed
        ((G.map (d.component A)).embed ((e.component (H.obj A)).embed x)))
  rw [J.composition, e'.natural]

end Capability.Operator

namespace HigherOperator
open Capability.Operator

/-- The independent recursion operator U(P)(D)=D∘P(D) of Article 4.
The outer and inner embeddings are the actual horizontal composition. -/
def composeInput (P : HigherOperator.{u}) : HigherOperator.{u} where
  obj D := D.compose (P.obj D)
  map e := FunctorEmbedding.horizontal e (P.map e)
  identity := by
    intro F A x
    change (F.map ((P.map (FunctorEmbedding.id F)).component A)).embed x = x
    rw [show (P.map (FunctorEmbedding.id F)).component A =
      RelationalEmbedding.id ((P.obj F).obj A) from
      RelationalEmbedding.extensional (P.identity F A)]
    exact F.identity ((P.obj F).obj A) x
  composition := by
    intro F G H f g A x
    have ep : (P.map (FunctorEmbedding.comp f g)).component A =
        RelationalEmbedding.comp ((P.map f).component A) ((P.map g).component A) :=
      RelationalEmbedding.extensional (P.composition f g A)
    change (H.map ((P.map (FunctorEmbedding.comp f g)).component A)).embed
      ((g.component ((P.obj F).obj A)).embed ((f.component ((P.obj F).obj A)).embed x)) = _
    rw [ep]
    exact FunctorEmbedding.horizontal_comp f g (P.map f) (P.map g) A x

end HigherOperator

namespace Capability.Operator

theorem HigherWellOrderPreservation.composeInput {P : HigherOperator.{u}}
    (h : HigherWellOrderPreservation P) : HigherWellOrderPreservation P.composeInput :=
  ⟨fun D ⟨d⟩ => by
    obtain ⟨p⟩ := h.preserve D ⟨d⟩
    exact ⟨d.compose p⟩⟩

end Capability.Operator

namespace RelationalOrder

/-- Induced suborder on any predicate. -/
def suborder (A : RelationalOrder.{u}) (p : A.Carrier → Prop) :
    RelationalOrder.{u} where
  Carrier := Subtype p
  lt a b := A.lt a.val b.val
  irrefl a := A.irrefl a.val
  trans a b c := A.trans a.val b.val c.val
  total a b := by
    rcases A.total a.val b.val with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

def subembed (A : RelationalOrder.{u}) (p : A.Carrier → Prop) :
    RelationalEmbedding (A.suborder p) A where
  embed := Subtype.val
  injective := fun _ _ => Subtype.ext
  exact := fun _ _ => Iff.rfl

end RelationalOrder

namespace Capability.Operator

/-- Maps agree on an element when they agree pointwise on its finite support.
This follows from the exact range axiom, not from proof irrelevance of supports. -/
theorem FiniteSupport.map_agree {F : OrderFunctor.{u}} (hF : FiniteSupport F)
    {A B : RelationalOrder.{u}} (f g : RelationalEmbedding A B)
    (x : (F.obj A).Carrier)
    (h : ∀ a ∈ hF.support A x, f.embed a = g.embed a) :
    (F.map f).embed x = (F.map g).embed x := by
  let p := fun a => a ∈ hF.support A x
  let inc := A.subembed p
  obtain ⟨z, hz⟩ := (hF.range inc x).mpr (fun a ha => ⟨⟨a,ha⟩,rfl⟩)
  have e : RelationalEmbedding.comp inc f = RelationalEmbedding.comp inc g :=
    RelationalEmbedding.extensional (fun a => h a.val a.property)
  rw [← hz, ← F.composition, ← F.composition, e]

/-- Every natural embedding of finite-support functors preserves supports
membership-exactly. The proof duplicates a point in a lexicographic
two-point fibre: any dropped point would distinguish two embeddings
which agree on the alleged smaller support. -/
theorem FunctorEmbedding.support_exact {F G : OrderFunctor.{u}}
    (e : FunctorEmbedding F G) (hF : FiniteSupport F) (hG : FiniteSupport G)
    (A : RelationalOrder.{u}) (x : (F.obj A).Carrier) (a : A.Carrier) :
    a ∈ hG.support A ((e.component A).embed x) ↔ a ∈ hF.support A x := by
  classical
  let two : RelationalOrder.{u} :=
    { Carrier := ULift (Fin 2)
      lt := fun x y => x.down.val < y.down.val
      irrefl := fun _ => Nat.lt_irrefl _
      trans := fun _ _ _ => Nat.lt_trans
      total := by
        intro x y
        rcases Nat.lt_trichotomy x.down.val y.down.val with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl (ULift.ext (Fin.ext h))
        · exact Or.inr (Or.inr h) }
  let B := RelationalOrder.indexedSum A (fun _ => two)
  let make (q : A.Carrier → Fin 2) : RelationalEmbedding A B :=
    { embed := fun x => ⟨x,⟨q x⟩⟩
      injective := fun _ _ h => congrArg PSigma.fst h
      exact := by
        intro x y
        constructor
        · intro h
          change PSigma.Lex A.lt (fun _ => two.lt) ⟨x,⟨q x⟩⟩ ⟨y,⟨q y⟩⟩ at h
          cases h with
          | left _ _ h => exact h
          | right _ h => exact False.elim (Nat.lt_irrefl _ h)
        · intro h
          exact .left _ _ h }
  let f := make (fun _ => 0)
  let g := make (fun b => if b = a then 1 else 0)
  have differ : f.embed a ≠ g.embed a := by
    intro h
    have h' := eq_of_heq (PSigma.mk.inj h).2
    have e' := congrArg (fun z : two.Carrier => z.down.val) h'
    simp at e'
  have same (b : A.Carrier) (hb : b ≠ a) : f.embed b = g.embed b := by
    simp only [f,g,make,ite_eq_right hb]
    rfl
  constructor
  · intro ha
    by_cases hn : a ∈ hF.support A x
    · exact hn
    · exfalso
      have ef : (F.map f).embed x = (F.map g).embed x :=
        hF.map_agree f g x (fun b hb => same b (fun he => hn (he ▸ hb)))
      have eg : (G.map f).embed ((e.component A).embed x) =
          (G.map g).embed ((e.component A).embed x) := by
        rw [← e.natural f, ← e.natural g, ef]
      have hmem := (hG.natural f ((e.component A).embed x) (f.embed a)).mpr ⟨a,ha,rfl⟩
      rw [eg] at hmem
      obtain ⟨b, hb, he⟩ := (hG.natural g _ _).mp hmem
      have hba : b = a := congrArg PSigma.fst he
      subst b
      exact differ he.symm
  · intro ha
    by_cases hn : a ∈ hG.support A ((e.component A).embed x)
    · exact hn
    · exfalso
      have eg : (G.map f).embed ((e.component A).embed x) =
          (G.map g).embed ((e.component A).embed x) :=
        hG.map_agree f g _ (fun b hb => same b (fun he => hn (he ▸ hb)))
      rw [← e.natural f, ← e.natural g] at eg
      have ef := (e.component B).injective _ _ eg
      have hmem := (hF.natural f x (f.embed a)).mpr ⟨a,ha,rfl⟩
      rw [ef] at hmem
      obtain ⟨b, hb, he⟩ := (hF.natural g _ _).mp hmem
      have hba : b = a := congrArg PSigma.fst he
      subst b
      exact differ he.symm

end Capability.Operator


namespace RelationalOrder

def natural : RelationalOrder.{u} where
  Carrier := ULift Nat
  lt a b := a.down < b.down
  irrefl _ := Nat.lt_irrefl _
  trans _ _ _ := Nat.lt_trans
  total := by
    intro a b
    rcases Nat.lt_trichotomy a.down b.down with h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (ULift.ext h)
    · exact Or.inr (Or.inr h)

theorem natural_wf : WellFounded (natural.{u}).lt :=
  InvImage.wf ULift.down Nat.lt_wfRel.wf

def singleton : RelationalOrder.{u} where
  Carrier := ULift Unit
  lt _ _ := False
  irrefl _ := id
  trans _ _ _ h _ := h
  total a b := Or.inl (ULift.ext (Subsingleton.elim a.down b.down))

theorem singleton_wf : WellFounded (singleton.{u}).lt :=
  ⟨fun a => .intro a (fun _ h => False.elim h)⟩

def two : RelationalOrder.{u} where
  Carrier := ULift Bool
  lt a b := a.down = false ∧ b.down = true
  irrefl a h := Bool.noConfusion (h.1.symm.trans h.2)
  trans _ _ _ h k := False.elim (Bool.noConfusion (h.2.symm.trans k.1))
  total := by
    rintro ⟨a⟩ ⟨b⟩
    cases a <;> cases b
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
    · exact Or.inl rfl

theorem two_wf : WellFounded (two.{u}).lt := by
  apply Subrelation.wf (r := InvImage (· < ·) (fun x : ULift Bool => x.down.toNat)) ?_
    (InvImage.wf _ Nat.lt_wfRel.wf)
  rintro ⟨a⟩ ⟨b⟩ ⟨ha,hb⟩
  change a=false at ha
  change b=true at hb
  subst a
  subst b
  exact Nat.zero_lt_succ 0

end RelationalOrder

namespace OrderFunctor

def constant (C : RelationalOrder.{u}) : OrderFunctor.{u} where
  obj _ := C
  map _ := RelationalEmbedding.id C
  identity _ _ := rfl
  composition _ _ _ := rfl

def binarySum (F G : OrderFunctor.{u}) : OrderFunctor.{u} :=
  indexedSum RelationalOrder.two (fun i => if i.down then G else F)

def orbitAt {S : Type u} (s : S) (f : S → S) : Nat → S
  | 0 => s
  | n+1 => f (orbitAt s f n)

/-- Pure orbit operation with a fixed iteration interface: each state
observation is followed by one separator. -/
def orbit {S : Type u} (s : S) (f : S → S) (p : S → OrderFunctor.{u}) :
    OrderFunctor.{u} :=
  indexedSum RelationalOrder.natural
    (fun i => (p (orbitAt s f i.down)).binarySum (constant RelationalOrder.singleton))

end OrderFunctor

namespace Capability.Operator

def FiniteSupport.constant (C : RelationalOrder.{u}) : FiniteSupport (OrderFunctor.constant C) where
  support _ _ := []
  natural := by intros; simp
  range := by intro A B f y; exact ⟨fun _ _ h => False.elim (List.not_mem_nil h),fun _ => ⟨y,rfl⟩⟩

def DilatorSpec.constant {C : RelationalOrder.{u}} (hC : WellFounded C.lt) :
    DilatorSpec (OrderFunctor.constant C) :=
  ⟨FiniteSupport.constant C,⟨fun _ _ => hC⟩⟩

def DilatorSpec.binarySum {F G : OrderFunctor.{u}} (hF : DilatorSpec F)
    (hG : DilatorSpec G) : DilatorSpec (F.binarySum G) :=
  DilatorSpec.indexedSum RelationalOrder.two_wf (fun i => by
    rcases i with ⟨b⟩
    cases b
    · exact hF
    · exact hG)

def DilatorSpec.orbit {S : Type u} {s : S} {f : S → S}
    {p : S → OrderFunctor.{u}} (h : ∀ x, DilatorSpec (p x)) :
    DilatorSpec (OrderFunctor.orbit s f p) :=
  DilatorSpec.indexedSum RelationalOrder.natural_wf
    (fun i => (h (OrderFunctor.orbitAt s f i.down)).binarySum
      (DilatorSpec.constant RelationalOrder.singleton_wf))

end Capability.Operator

end OrdinalAnalysis

#print axioms OrdinalAnalysis.OrderFunctor.compose
#print axioms OrdinalAnalysis.Capability.Operator.FiniteSupport.compose
#print axioms OrdinalAnalysis.Capability.Operator.DilatorSpec.compose

#print axioms OrdinalAnalysis.RelationalOrder.indexedSum_wf
#print axioms OrdinalAnalysis.Capability.Operator.FiniteSupport.indexedSum
#print axioms OrdinalAnalysis.Capability.Operator.DilatorSpec.indexedSum

#print axioms OrdinalAnalysis.HigherOperator.composeInput
#print axioms OrdinalAnalysis.Capability.Operator.HigherWellOrderPreservation.composeInput

#print axioms OrdinalAnalysis.Capability.Operator.FiniteSupport.map_agree
#print axioms OrdinalAnalysis.Capability.Operator.FunctorEmbedding.support_exact

#print axioms OrdinalAnalysis.Capability.Operator.DilatorSpec.orbit
