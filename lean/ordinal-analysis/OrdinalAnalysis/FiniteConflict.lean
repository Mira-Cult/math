import OrdinalAnalysis.ReflectionGrowth
import Std

/-! A finite conflict family reduces a validation condition on all
streams to actual well-foundedness of finitely many relations. The
origin of the conflict family and the source-side adequacy proof
are separate; this is a reusable abstract Boolean reduction. -/
set_option autoImplicit false
namespace OrdinalAnalysis
universe u v

structure Capability.Strength.FiniteWFReduction {Stage : Type u} {Code : Type v}
    (validation : Stage → Prop) (relations : Stage → List (Code → Code → Prop)) : Prop where
  exact : ∀ h, validation h ↔ ∀ r, r ∈ relations h → WellFounded r

namespace FiniteConflict

abbrev Relation := Nat → Nat → Prop
abbrev Stream := Nat → Nat

def NoDescent (r : Relation) : Prop :=
  ∀ f : Stream, ∃ i, ¬ r (f (i+1)) (f i)

theorem noDescent_iff_wf (r : Relation) : NoDescent r ↔ WellFounded r := by
  classical
  constructor
  · intro nd
    constructor
    intro a
    apply Classical.byContradiction
    intro bad
    have next : ∀ x, ¬ Acc r x → ∃ y, r y x ∧ ¬ Acc r y := by
      intro x hx
      apply Classical.byContradiction
      intro impossible
      apply hx
      constructor
      intro y hy
      apply Classical.byContradiction
      intro notAcc
      exact impossible ⟨y,hy,notAcc⟩
    let step : (x : {x : Nat // ¬ Acc r x}) → {y : Nat // ¬ Acc r y} :=
      fun x => ⟨Classical.choose (next x.val x.property),
        (Classical.choose_spec (next x.val x.property)).2⟩
    let path : Nat → {x : Nat // ¬ Acc r x} :=
      fun n => Nat.rec ⟨a,bad⟩ (fun _ x => step x) n
    obtain ⟨i,hi⟩ := nd (fun n => (path n).val)
    apply hi
    change r (path (i+1)).val (path i).val
    rw [show path (i+1) = step (path i) from rfl]
    exact (Classical.choose_spec (next (path i).val (path i).property)).1
  · intro wf f
    apply Classical.byContradiction
    intro noFailure
    have edges : ∀ n, r (f (n+1)) (f n) := by
      intro n
      apply Classical.byContradiction
      intro h
      exact noFailure ⟨n,h⟩
    have absent : ∀ a, Acc r a → ∀ n, f n = a → False := by
      intro a acc
      induction acc with
      | intro x _ ih =>
        intro n eq
        have edge : r (f (n+1)) x := eq ▸ edges n
        exact ih _ edge (n+1) rfl
    exact absent (f 0) (wf.apply _) 0 rfl

def Hitting (edges : List (List Nat)) (H : List Nat) : Prop :=
  ∀ edge, edge ∈ edges → ∃ e, e ∈ edge ∧ e ∈ H

def hittingCheck (edges : List (List Nat)) (H : List Nat) : Bool :=
  edges.all fun edge => edge.any fun e => H.contains e

theorem hittingExact (edges : List (List Nat)) (H : List Nat) :
    hittingCheck edges H = true ↔ Hitting edges H := by
  simp [hittingCheck,Hitting,List.all_eq_true,List.any_eq_true]

def roster (edges : List (List Nat)) : List Nat := edges.flatten

/-- Every finite hitting list may be retained; pruning to minimal
hitting sets is an optional finite optimization, not needed for
the exact validation equivalence. -/
def allSublists : List Nat → List (List Nat)
  | [] => [[]]
  | a::rest => allSublists rest ++ (allSublists rest).map (fun xs => a::xs)

theorem filter_mem_sublists (p : Nat → Bool) (xs : List Nat) :
    xs.filter p ∈ allSublists xs := by
  induction xs with
  | nil => simp [allSublists]
  | cons a xs ih =>
    cases h : p a
    · simp [allSublists,h,ih]
    · simp [allSublists,h,List.mem_map,ih]

def hittingLists (edges : List (List Nat)) : List (List Nat) :=
  (allSublists (roster edges)).filter (hittingCheck edges)

def intersection (R : Nat → Relation) (H : List Nat) : Relation :=
  fun a b => ∀ e, e ∈ H → R e a b

def Winner (edges : List (List Nat)) (R : Nat → Relation) : Prop :=
  ∀ f : Stream, ∃ edge, edge ∈ edges ∧
    ∀ e, e ∈ edge → ∃ i, ¬ R e (f (i+1)) (f i)

theorem winner_iff_noDescent (edges : List (List Nat)) (R : Nat → Relation) :
    Winner edges R ↔
      ∀ H, H ∈ hittingLists edges → NoDescent (intersection R H) := by
  classical
  constructor
  · intro win H hH f
    obtain ⟨edge,he,fail⟩ := win f
    unfold hittingLists at hH
    have hits := (hittingExact edges H).mp (List.mem_filter.mp hH).2
    obtain ⟨e,hee,heH⟩ := hits edge he
    obtain ⟨i,hi⟩ := fail e hee
    exact ⟨i,fun h => hi (h e heH)⟩
  · intro nd f
    apply Classical.byContradiction
    intro failure
    let good : Nat → Bool := fun e => decide (∀ i, R e (f (i+1)) (f i))
    let H := (roster edges).filter good
    have hit : Hitting edges H := by
      intro edge he
      apply Classical.byContradiction
      intro nohit
      have allfail : ∀ e, e ∈ edge → ∃ i, ¬ R e (f (i+1)) (f i) := by
        intro e ee
        apply Classical.byContradiction
        intro nofail
        have all : ∀ i, R e (f (i+1)) (f i) := by
          intro i
          apply Classical.byContradiction
          intro h
          exact nofail ⟨i,h⟩
        have re : e ∈ roster edges := List.mem_flatten.mpr ⟨edge,he,ee⟩
        have eh : e ∈ H := List.mem_filter.mpr ⟨re,by simp [good,all]⟩
        exact nohit ⟨e,ee,eh⟩
      exact failure ⟨edge,he,allfail⟩
    have member : H ∈ hittingLists edges := by
      unfold hittingLists
      apply List.mem_filter.mpr
      exact ⟨filter_mem_sublists good (roster edges),(hittingExact edges H).mpr hit⟩
    obtain ⟨i,hi⟩ := nd H member f
    apply hi
    intro e he
    have hg := (List.mem_filter.mp he).2
    change decide (∀ i, R e (f (i+1)) (f i)) = true at hg
    exact (of_decide_eq_true hg) i

def relations (edges : List (List Nat)) (R : Nat → Relation) : List Relation :=
  (hittingLists edges).map (intersection R)

theorem winner_iff_wf (edges : List (List Nat)) (R : Nat → Relation) :
    Winner edges R ↔ ∀ r, r ∈ relations edges R → WellFounded r := by
  rw [winner_iff_noDescent]
  constructor
  · intro h r hr
    obtain ⟨H,hH,rfl⟩ := List.mem_map.mp hr
    exact (noDescent_iff_wf _).mp (h H hH)
  · intro h H hH
    exact (noDescent_iff_wf _).mpr (h _ (List.mem_map.mpr ⟨H,hH,rfl⟩))

theorem reduction (edges : Nat → List (List Nat)) (R : Nat → Nat → Relation) :
    Capability.Strength.FiniteWFReduction (fun n => Winner (edges n) (R n))
      (fun n => relations (edges n) (R n)) :=
  ⟨fun n => winner_iff_wf (edges n) (R n)⟩

end FiniteConflict
end OrdinalAnalysis

#print axioms OrdinalAnalysis.FiniteConflict.noDescent_iff_wf
#print axioms OrdinalAnalysis.FiniteConflict.winner_iff_wf
#print axioms OrdinalAnalysis.FiniteConflict.reduction
