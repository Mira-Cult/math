import FiniteOrderAnalysis.MasterCutStock
import AggregateCapabilities
import OrdinalAnalysis.Autonomous
import OrdinalAnalysis.Adapters

/-! A single raw numerical master, with its actual grade and width
initial segments. The source proof uses the literal comparison of
each padded width cut, not just an ordinal-isomorphic separate order. -/
set_option autoImplicit false

namespace FiniteOrderAnalysis.MasterGradePositions
open OrdinalAnalysis Aperture Aperture.Bridge Aperture.Batch
open NativeLongAsk.OrderSemantic.AggregateCalibration (stockNamedBase literalOrder numericalWFMeaning)
open Aperture.Formula Z3Source
open scoped Classical

noncomputable section

def hierarchyOrder : OrdinalAnalysis.Order Nat := ⟨fun _=>True,master.lt⟩
def hierarchyGrade (g x : Nat) : Prop := master.lt x (gradeRoot g)
def hierarchyCut (g d x : Nat) : Prop := Within g d x

theorem hierarchyGrades :
    Capability.Notation.InitialSegmentExhaustion hierarchyOrder hierarchyGrade where
  subset _ _ _ := trivial
  nested n m hn x h := by
    apply (precedesRoot _ _).mpr
    rcases (precedesRoot _ _).mp h with e|e|⟨e,t⟩
    · exact .inl e
    · exact .inr (.inl (by omega))
    · by_cases he:n=m
      · exact .inr (.inr ⟨e.trans he,t⟩)
      · exact .inr (.inl (by omega))
  initial _ _ _ _ h e := master.trans e h
  exhaustive x _ := ⟨(decode x).1+1,(precedesRoot _ _).mpr (.inr (.inl (by omega)))⟩

theorem hierarchyCuts (g : Nat) :
    Capability.Notation.InitialSegmentExhaustion (hierarchyOrder.cut (hierarchyGrade g))
      (hierarchyCut g) where
  subset _ _ h := (precedesRoot _ _).mpr <| h.elim Or.inl
    (fun e=>.inr (e.elim Or.inl (fun ⟨a,b,_⟩=>.inr ⟨a,b⟩)))
  nested _ _ hn _ h := h.elim Or.inl (fun e=>.inr (e.elim Or.inl
    (fun ⟨h1,h2,h3⟩=>.inr ⟨h1,h2,Nat.le_trans h3 hn⟩)))
  initial _ _ _ _ h e := withinDown h e
  exhaustive x h := ⟨widthOf x,belowRootWithin h⟩

/-- Exact semantic transfer in both directions. On advised width
names the literal comparison is exactly the original master; outside
it the same PR program orders the remaining names numerically first. -/
theorem hierarchyCutWFMeaning (g d : Nat) :
    WellFoundedSpec (literalOrder (literalCut g d)) ↔
      WellFoundedSpec (hierarchyOrder.cut (hierarchyCut g d)) := by
  let R (a b : Nat) : Prop := test (literalCut g d) a b=1
  have e : ∀ a b, Within g d a → Within g d b → (R a b ↔ master.lt a b) := by
    intro a b ha hb
    simp [R,literalCutExact,ha,hb]
  constructor
  · intro h
    constructor
    apply Subrelation.wf (r:=InvImage (literalOrder (literalCut g d)).lt
      (fun a : (hierarchyOrder.cut (hierarchyCut g d)).Carrier=>⟨a.val,trivial⟩)) _
      (InvImage.wf _ h.wf)
    intro a b h'
    exact (e _ _ a.property b.property).mpr h'
  · intro h
    have invalidAcc : ∀ a, ¬Within g d a → Acc R a := by
      intro a
      induction a using Nat.strongRecOn with
      | ind a ih =>
        intro ha
        constructor
        intro b hb
        have hnb : ¬Within g d b := by
          intro hx
          simp [R,literalCutExact,hx,ha] at hb
        have hb' : b<a := by
          simpa [R,literalCutExact,hnb,ha] using hb
        exact ih b hb' hnb
    have validAcc (a : (hierarchyOrder.cut (hierarchyCut g d)).Carrier) : Acc R a.val := by
      induction a using h.wf.induction with
      | h a ih =>
        constructor
        intro b hb
        by_cases h' : Within g d b
        · exact ih ⟨b,h'⟩ ((e _ _ h' a.property).mp hb)
        · exact invalidAcc b h'
    have wf : WellFounded R := ⟨fun a=>by
      by_cases h' : Within g d a
      · exact validAcc ⟨a,h'⟩
      · exact invalidAcc a h'⟩
    exact ⟨InvImage.wf Subtype.val wf⟩

def hierarchyFormula (g d : Nat) : Fm := WO (formula (literalCut g d))

theorem hierarchyMeaning (g d : Nat) :
    Capability.Justification.FormulaMeaning (Aperture.Model.holds Aperture.Model.initial)
      (hierarchyFormula g d) (WellFoundedSpec (hierarchyOrder.cut (hierarchyCut g d))) :=
  ⟨(numericalWFMeaning _).trans (hierarchyCutWFMeaning g d)⟩

def hierarchyProof (g d : Nat) :
    Capability.Justification.ObjectWF (stockNamedBase (g+2))
      (hierarchyOrder.cut (hierarchyCut g d))
      (Aperture.Model.holds Aperture.Model.initial) (hierarchyFormula g d) where
  meaning:=hierarchyMeaning g d
  derivation:=⟨Classical.choose (literalCutStock g d),
    decide_eq_true (Classical.choose_spec (literalCutStock g d))⟩

def operationalHierarchy :
    Capability.Justification.UniformTheoryHierarchy hierarchyOrder hierarchyGrade hierarchyCut
      (fun g=>stockNamedBase (g+2)) (fun _=>Aperture.Model.holds Aperture.Model.initial)
      hierarchyFormula where
  grades:=hierarchyGrades
  cuts:=hierarchyCuts
  cutProof:=hierarchyProof

/-- The capability target fixes the entire family of actual object bases
and formulas, as well as the raw master and cut predicates. -/
structure HierarchyTarget where
  order : OrdinalAnalysis.Order Nat
  grade : Nat → Nat → Prop
  cut : Nat → Nat → Nat → Prop
  base : Nat → NamedBase
  truth : ∀ g,(base g).presentation.Formula → Prop
  formula : ∀ g,Nat → (base g).presentation.Formula

abbrev HierarchyDictionary (T : HierarchyTarget) :=
  Capability.Justification.UniformTheoryHierarchy T.order T.grade T.cut T.base T.truth T.formula

def hierarchyKey : Adapters.AdapterKey :=
  ⟨"Finite-order arithmetic (all finite grades)", "Operational raw master width cuts", none⟩

def hierarchyProfile : Adapters.Profile hierarchyKey HierarchyTarget :=
  ⟨⟨hierarchyOrder,hierarchyGrade,hierarchyCut,(fun g=>stockNamedBase (g+2)),
    (fun _=>Aperture.Model.holds Aperture.Model.initial),hierarchyFormula⟩⟩

scoped instance hierarchyProvides : Adapters.Provides hierarchyProfile HierarchyDictionary :=
  Adapters.provide hierarchyProfile HierarchyDictionary operationalHierarchy

/-- A client retrieves precisely the nominated master/cut/source family
through the ordinary adapter-instance mechanism. -/
def hierarchyFromProfile : HierarchyDictionary hierarchyProfile.target :=
  Adapters.evidence hierarchyProfile HierarchyDictionary

example : Adapters.Provides hierarchyProfile HierarchyDictionary := inferInstance

#print axioms hierarchyFromProfile
#print axioms hierarchyGrades
#print axioms hierarchyCuts
#print axioms hierarchyCutWFMeaning
#print axioms hierarchyProof
#print axioms operationalHierarchy

end
end FiniteOrderAnalysis.MasterGradePositions
