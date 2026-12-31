import ArithmeticCoding.Numeric
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Ordinal.Family

/-! Initial-segment closure of literal PR order presentations. The
certified-family assumptions are exactly the relative hypotheses of
Article 1 Proposition 5.2, not an axiomatization of any particular T. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Presentations
open Aperture Bridge Code Ordinal

structure Presentation where
  domain : PR 1
  comparison : PR 2

def Presentation.Carrier (P : Presentation) : Type :=
  { n : Nat // unary P.domain n = 1 }

def Presentation.before (P : Presentation) (x y : P.Carrier) : Prop :=
  test P.comparison x.val y.val = 1

def Presentation.cut (P : Presentation) (a : P.Carrier) : Presentation where
  domain := eqIf P.domain (constant 1)
    (eqIf (two P.comparison (.proj 0) (constant a.val)) (constant 1) (constant 1) .zero) .zero
  comparison := P.comparison

theorem cutDomain (P : Presentation) (a : P.Carrier) (x : Nat) :
    unary (P.cut a).domain x = 1 ↔ unary P.domain x = 1 ∧ test P.comparison x a.val = 1 := by
  simp only [Presentation.cut,unary,runEq,runConstant,runTwo,PR.eval,cons,Fin.cases_zero]
  split <;> simp_all

def cutIso (P : Presentation) (a : P.Carrier) :
    (P.cut a).before ≃r Subrel P.before (P.before · a) where
  toFun x := ⟨⟨x.val,((cutDomain P a x.val).mp x.property).1⟩,
    ((cutDomain P a x.val).mp x.property).2⟩
  invFun x := ⟨x.val.val,(cutDomain P a x.val.val).mpr ⟨x.val.property,x.property⟩⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl
  map_rel_iff' := Iff.rfl

theorem cutWellOrder (P : Presentation) (a : P.Carrier) [IsWellOrder P.Carrier P.before] :
    IsWellOrder (P.cut a).Carrier (P.cut a).before :=
  (cutIso P a).toRelEmbedding.isWellOrder

theorem cutType (P : Presentation) (a : P.Carrier) [IsWellOrder P.Carrier P.before] :
    let := cutWellOrder P a
    type (P.cut a).before = typein P.before a := by
  let := cutWellOrder P a
  exact (cutIso P a).ordinalType_congr.trans (type_subrel P.before a)

structure Family where
  Certified : Presentation → Prop
  wellOrder : ∀ P, Certified P → IsWellOrder P.Carrier P.before
  closedCuts : ∀ P, Certified P → ∀ a : P.Carrier, Certified (P.cut a)

def Family.hasType (F : Family) (a : Ordinal.{0}) : Prop :=
  ∃ P, ∃ h : F.Certified P, @type P.Carrier P.before (F.wellOrder P h) = a

/-- Exact attainment of every smaller ordinal by certified initial
segments, from an actual PR-domain restriction. -/
theorem entireInterval (F : Family) (Λ : Ordinal.{0})
    (upper : ∀ a, F.hasType a → a < Λ)
    (cofinal : ∀ a < Λ, ∃ b, F.hasType b ∧ a < b) :
    ∀ a, F.hasType a ↔ a < Λ := by
  intro a
  constructor
  · exact upper a
  · intro lt
    obtain ⟨b,⟨P,hp,eq⟩,sm⟩ := cofinal a lt
    let := F.wellOrder P hp
    have small : a < type P.before := by rw [eq]; exact sm
    let x := enum P.before ⟨a,small⟩
    let hcut := F.closedCuts P hp x
    refine ⟨P.cut x,hcut,?_⟩
    rw [show @type (P.cut x).Carrier (P.cut x).before (F.wellOrder _ hcut) =
      @type (P.cut x).Carrier (P.cut x).before (cutWellOrder P x) from rfl,
      cutType]
    exact typein_enum _ _

#print axioms cutType
#print axioms entireInterval
end OrdinalProperties.Presentations
