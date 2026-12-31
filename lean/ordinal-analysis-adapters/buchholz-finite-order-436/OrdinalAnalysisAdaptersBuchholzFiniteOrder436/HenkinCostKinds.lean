import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostSystemF
import FiniteOrderAnalysis.Internal.ApertureDiagramDecode
set_option autoImplicit false
set_option maxHeartbeats 150000
open scoped Classical
namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion
open Aperture.Tier
noncomputable section
variable {B : Base}

/-- Kind j is represented by a name at source sort j+1. The outer
set constructor makes the name type definitionally Nat even when j
is variable. -/
def lowerSort : Nat→SortTy
  | 0=>.nat
  | j+1=>.set (lowerSort j)
def kindSort (j : Nat) := SortTy.set (lowerSort j)

theorem lowerLevel (j : Nat) : (lowerSort j).level=j := by
  induction j with
  | zero=>rfl
  | succ j ih=>simp [lowerSort,SortTy.level,ih]

theorem kindLevel (j : Nat) : (kindSort j).level=j+1 := by
  simp [kindSort,SortTy.level,lowerLevel]

/-- Canonical graph names have only actual tagged entries, with
recursively canonical inputs. This removes extraneous-set ambiguity
when semantic functions are represented by a source name. -/
def NameValid (B : Base) : Nat→Nat→Prop
  | 0,_=>True
  | j+1,F=>∀ t : Nat,Aperture.Names.Mixed.Member B.table (kindSort j) t F→
      ∃ X : Nat,NameValid B j X ∧ ∃ n : NumTm,Tag B.table (kindSort j) X n t

def AppName (B : Base) (j F X : Nat) (v : Q B) : Prop :=
  ∃ t : Nat,Tag B.table (kindSort j) X (raw v) t ∧ Aperture.Names.Mixed.Member B.table (kindSort j) t F

def NameRep (B : Base) : (j : Nat)→Nat→Obj (Rel B) j→Prop
  | 0,A,P=>P=Mem B A
  | j+1,F,f=>NameValid B (j+1) F ∧
    ∀ X x,NameRep B j X x→f x=AppName B j F X

theorem NameRep.valid {j A : Nat} {x : Obj (Rel B) j}
    (h : NameRep B j A x) : NameValid B j A := by
  cases j with
  | zero=>trivial
  | succ j=>exact h.1

theorem appSame {j : Nat} (bound : (kindSort (j+1)).level<B.level)
    {F G X Y : Nat} (ef : Same B.table (kindSort (j+1)) F G)
    (ex : Same B.table (kindSort j) X Y) :
    AppName B j F X=AppName B j G Y := by
  have low : (kindSort j).level<B.level := Nat.lt_of_succ_lt bound
  funext v
  apply propext
  constructor
  · rintro ⟨t,ht,hm⟩
    exact ⟨t,Tag.change B.enough low ht ex (Equal.refl B.enough _), Aperture.Names.Mixed.Member.replace bound ef hm⟩
  · rintro ⟨t,ht,hm⟩
    exact ⟨t,Tag.change B.enough low ht (Same.symm low ex) (Equal.refl B.enough _),
      Aperture.Names.Mixed.Member.replace bound (Same.symm bound ef) hm⟩

/-- Both existence of a semantic representative for each canonical
name, and extensional uniqueness of its source name. Higher-kind
representatives are not assumed to be every external set-function. -/
theorem nameRepFacts (j : Nat) (bound : (kindSort j).level<B.level) :
    (∀ A,NameValid B j A→∃ x,NameRep B j A x) ∧
    (∀ A C x,NameRep B j A x→NameRep B j C x→Same B.table (kindSort j) A C) := by
  induction j with
  | zero=>
    refine ⟨fun A _=>⟨Mem B A,rfl⟩,?_⟩
    intro A C x ha hc
    have eq : Mem B A=Mem B C := ha.symm.trans hc
    apply sameSets B.table bound
    intro n
    have h:=congrFun eq (lit B n)
    unfold Mem at h
    have en := raw_lit B n
    constructor
    · intro hn
      exact Aperture.Names.Mixed.Member.change bound en (h ▸ Aperture.Names.Mixed.Member.change bound (Equal.symm B.enough en) hn)
    · intro hn
      exact Aperture.Names.Mixed.Member.change bound en (h.symm ▸ Aperture.Names.Mixed.Member.change bound (Equal.symm B.enough en) hn)
  | succ j ih=>
    have low : (kindSort j).level<B.level := Nat.lt_of_succ_lt bound
    obtain ⟨exRep,uniq⟩:=ih low
    constructor
    · intro F hF
      let f : Obj (Rel B) (j+1) := fun x=>
        if h : ∃ X,NameRep B j X x then AppName B j F (Classical.choose h) else fun _=>False
      refine ⟨f,hF,?_⟩
      intro X x hx
      have hExists : ∃ A : Nat,NameRep B j A x := ⟨X,hx⟩
      unfold f
      rw [dite_eq_left hExists]
      exact appSame bound (Same.refl bound F) (uniq _ X x (Classical.choose_spec hExists) hx)
    · intro F G f hF hG
      apply sameSets B.table bound
      intro t
      have transfer {U V : Nat} (hu : NameRep B (j+1) U f) (hv : NameRep B (j+1) V f)
          (hm : Aperture.Names.Mixed.Member B.table (kindSort j) t U) : Aperture.Names.Mixed.Member B.table (kindSort j) t V := by
        obtain ⟨X,hX,n,ht⟩:=hu.1 t hm
        obtain ⟨x,hx⟩:=exRep X hX
        have ht' : Tag B.table (kindSort j) X (raw (lit B n)) t :=
          Tag.change B.enough low ht (Same.refl low X) (Equal.symm B.enough (raw_lit B n))
        have ha : AppName B j U X (lit B n) := ⟨t,ht',hm⟩
        rw [←hu.2 X x hx,hv.2 X x hx] at ha
        obtain ⟨u,hu',hm'⟩:=ha
        exact Aperture.Names.Mixed.Member.change bound (Tag.unique B.enough low hu' ht') hm'
      exact ⟨transfer hF hG,transfer hG hF⟩

theorem RepExists (j : Nat) (bound : (kindSort j).level<B.level) (A : Nat)
    (h : NameValid B j A) : ∃ x,NameRep B j A x := (nameRepFacts j bound).1 A h

theorem RepUniqueName {j A C : Nat} {x : Obj (Rel B) j} (bound : (kindSort j).level<B.level)
    (ha : NameRep B j A x) (hc : NameRep B j C x) :
    Same B.table (kindSort j) A C := (nameRepFacts j bound).2 A C x ha hc

#print axioms nameRepFacts
end
end FiniteOrderAnalysis.HenkinCostAccessibility
