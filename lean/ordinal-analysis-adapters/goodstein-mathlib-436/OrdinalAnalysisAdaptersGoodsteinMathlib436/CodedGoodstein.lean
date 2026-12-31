import L2Logic.CodedOmega
import OrdinalAnalysisAdaptersGoodsteinMathlib436.OmegaModel

/-! Transfer the actual Goodstein theorem to a roster coded by a single
real, with its supplied compositional truth real. Arithmetic graph
representation is isolated explicitly; the representation assumptions
are not a well-foundedness or termination assumption. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.CodedOmega L2Logic.L2
open OrdinalProperties.OmegaList Aperture.Bridge

def Present (R : Real) (P : Nat → Prop) : Prop :=
  ∃ i, ∀ n, member R i n ↔ P n

def Arithmetical (R : Real) (P : Nat → Prop) : Prop :=
  ∃ (p : Form) (a b : Assignment) (x : Nat), IsArith p ∧
    ∀ n, holds R ((x,n)::a) b p ↔ P n

theorem present_of_formula {R S : Real} (h : Compositional R S)
    (c : Comprehension S R) {P : Nat→Prop} (p : Arithmetical R P) :
    Present R P := by
  obtain ⟨φ,a,b,x,ha,he⟩ := p
  obtain ⟨i,hi⟩ := comprehension_semantic h c φ ha a b x
  exact ⟨i,fun n => (hi n).trans (he n)⟩

def graphSet (f : Nat→Nat) (p : Nat) : Prop :=
  f (unpair p).1=(unpair p).2

def numGraph (R : Real) (f : Nat→Nat) : Prop := Present R (graphSet f)

def listCode : List Nat → Nat
  | [] => 0
  | x::xs => pair x (listCode xs)+1

def listGraph (R : Real) (f : Nat→List Nat) : Prop :=
  numGraph R (fun n => listCode (f n))

/-- These are the precise arithmetical-representation obligations for the
three graph closures in OmegaList and the two concrete clock graphs.
This record does NOT supply any well-ordering, proof soundness or
Goodstein termination conclusion. -/
structure GraphFormulas (R : Real) : Prop where
  coordinate : ∀ s, listGraph R s → ∀ N k,
    Arithmetical R (graphSet (fun j => (s (N+j)).getD k 0))
  drops : ∀ f, numGraph R f →
    Arithmetical R (fun p => DropGraph rawR f (unpair p).1 (unpair p).2)
  stable : ∀ s, listGraph R s →
    Arithmetical R (fun p => StableCoordinate s (unpair p).1 (unpair p).2)
  primitive : ∀ f : Nat→Nat, Primrec f → Arithmetical R (graphSet f)
  expand : ∀ f, numGraph R f →
    Arithmetical R (graphSet (fun n => listCode (expandCodes f n)))

/-- Actual indexed roster membership, derived from comprehension and
explicit formula representations. No arbitrary external graph is admitted. -/
def towerRoster {R S : Real} (h : Compositional R S)
    (c : Comprehension S R) (G : GraphFormulas R) : TowerRoster where
  model := {
    nums := numGraph R
    lists := listGraph R
    coordinate := fun s hs N k => present_of_formula h c (G.coordinate s hs N k)
    drops := by
      intro f hf g hg
      have p := present_of_formula h c (G.drops f hf)
      obtain ⟨i,hi⟩ := p
      exact ⟨i,fun n => (hi n).trans (hg _ _).symm⟩
    stable := by
      intro s hs g hg
      obtain ⟨i,hi⟩ := present_of_formula h c (G.stable s hs)
      exact ⟨i,fun n => (hi n).trans (hg _ _).symm⟩ }
  primitive := fun f hf => present_of_formula h c (G.primitive f hf)
  expand := fun f hf => present_of_formula h c (G.expand f hf)

theorem codedTowerWO {R S : Real} (h : Compositional R S)
    (c : Comprehension S R) (G : GraphFormulas R) (j : Nat) :
    WO (towerRoster h c G).model (domain j) :=
  modelTowerWO (towerRoster h c G) j

theorem codedGoodstein {R S : Real} (h : Compositional R S)
    (c : Comprehension S R) (G : GraphFormulas R) :
    ∀ n, ∃ i, run n i = 0 := modelGoodstein (towerRoster h c G)

/-- Concrete totality sentence built from an ordinary arithmetic
representation of the zero test. -/
def totalityFormula (p : PALogic.Spec.PA.Form) : PALogic.Spec.PA.Form :=
  .all 0 (.ex 1 p)

theorem totalityFormula_exact (p : PALogic.Spec.PA.Form)
    (repr : ∀ n i : Nat, p.holds (lookup [(1,i),(0,n)]) ↔ run n i=0) :
    (totalityFormula p).holds (lookup []) ↔ ∀ n, ∃ i, run n i=0 := by
  change (∀ n, ¬∀ i, ¬p.holds (lookup [(1,i),(0,n)])) ↔ _
  simp only [repr]
  exact forall_congr' fun n => Classical.not_forall_not

theorem modelSatisfiesTotality {R S : Real} (h : Compositional R S)
    (c : Comprehension S R) (G : GraphFormulas R)
    (p : PALogic.Spec.PA.Form)
    (repr : ∀ n i : Nat, p.holds (lookup [(1,i),(0,n)]) ↔ run n i=0) :
    Sat S [] [] (ofPA (totalityFormula p)) := by
  apply (coded_pa_absolute h _ _ _).mpr
  exact (totalityFormula_exact p repr).mpr (codedGoodstein h c G)

#print axioms present_of_formula
#print axioms codedTowerWO
#print axioms codedGoodstein
#print axioms modelSatisfiesTotality
end OrdinalProperties.Goodstein.Coded
