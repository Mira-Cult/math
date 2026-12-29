import GradedClocks.Internal.ApertureOrder
import FiniteOrderAnalysis.Internal.ApertureChecked
import FiniteOrderAnalysis.Internal.ApertureStrategy

namespace Aperture
open Bridge Descent Formula Tree Batch

-- The assignment takes the checked proof itself. It has no external
-- well-foundedness argument. The order laws only enter rank comparison.
structure StrictInput extends Input formula where
  binary : ∀ y x, test code y x = 0 ∨ test code y x = 1
  irreflexive : ∀ x, test code x x ≠ 1
  transitive : ∀ {x y z}, test code x y = 1 → test code y z = 1 → test code x z = 1
  linear : ∀ x y, x = y ∨ test code x y = 1 ∨ test code y x = 1

def StrictInput.rel (i : StrictInput) (x y : Nat) := test i.code x y = 1

theorem strictWF (i : StrictInput) : WellFounded i.rel := Model.checkedWF i.toInput

def StrictInput.exampleOf (i : StrictInput) : Example formula where
  toInput := i.toInput
  order := ⟨i.rel,fun x y => inferInstanceAs (Decidable (test i.code x y = 1)),
    i.irreflexive,i.transitive,i.linear,strictWF i⟩
  same y x := by
    change test i.code y x = if test i.code y x = 1 then 1 else 0
    rcases i.binary y x with e|e <;> simp [e]

theorem proofToClock (s : Stages formula) (i : StrictInput) :
    let d := s.index i.toInput
    let p := s.program i.toInput
    let tree := Raw.runTree p (s.fitsIndex i.toInput) false
    let E := i.exampleOf.order
    Clean (Raw.rules (Raw.annotate p (s.fitsIndex i.toInput))) start ∧
    tree = descent E ∧ bounded E tree whole ∧ covers E tree whole ∧
    tree ≼ cap d false ∧ cap d false ≼ Q false d ∧
    Strategy.Exact (path diagonal (bit diagonal) tree 0 0) tree ∧
    Strategy.Exact (path diagonal (receipt diagonal) tree 0 0) tree := by
  dsimp only
  have eq := transfer s i.exampleOf
  refine ⟨translatedClean s _,eq,?_,?_,Raw.upper _ _ _,capQ _ _,
    Strategy.exactService (bitSep _) _,Strategy.exactService (receiptSep _) _⟩
  · exact eq.symm ▸ rootBound i.exampleOf.order
  · exact eq.symm ▸ rootCovers i.exampleOf.order

theorem orderExt {E F : Order} (h : ∀ x y, E.lt x y ↔ F.lt x y) : E = F := by
  have e : E.lt = F.lt := funext fun x => funext fun y => propext (h x y)
  cases E with
  | mk lt test _ _ _ _ =>
    cases F with
    | mk lt' test' _ _ _ _ =>
      change lt = lt' at e
      subst lt'
      have eq : test = test' := funext fun x => funext fun y => Subsingleton.elim _ _
      subst test'
      rfl

theorem strictInputs (u : Tree Nat) :
    ThetaBound formula u ↔ ∀ i : StrictInput, descent i.exampleOf.order ≼ u := by
  constructor
  · exact fun h i => h i.exampleOf
  intro h e
  have exactTest (x y) : test e.code x y = 1 ↔ e.order.lt x y := by
    rw [e.same]
    split <;> simp_all
  let i : StrictInput := {
    toInput := e.toInput
    binary := fun y x => by rw [e.same]; split <;> simp
    irreflexive := fun x hx => e.order.irrefl x ((exactTest x x).mp hx)
    transitive := fun a b => (exactTest _ _).mpr
      (e.order.trans ((exactTest _ _).mp a) ((exactTest _ _).mp b))
    linear := fun x y => by rw [exactTest,exactTest]; exact e.order.total _ _ }
  have same : descent i.exampleOf.order = descent e.order :=
    congrArg descent (orderExt exactTest)
  rw [← same]
  exact h i

-- This equivalence uses only source soundness and the batch adversary.
-- It precedes any translation of proofs into raw programs.
theorem checkedAdaptive (C : Codec) (u : Tree Nat) :
    AdaptiveBound formula C u ↔ ∀ i : StrictInput, descent i.exampleOf.order ≼ u :=
  (adaptive C u).trans (strictInputs u)

theorem checkedTasks (i : StrictInput) :
    let t := descent i.exampleOf.order
    Strategy.Exact (path diagonal (bit diagonal) t 0 0) t ∧
    Strategy.Exact (path diagonal (receipt diagonal) t 0 0) t :=
  ⟨Strategy.exactService (bitSep _) _,Strategy.exactService (receiptSep _) _⟩

theorem sameCeiling (s : Stages formula) (gen : KB.Generated formula)
    (full : Bool) (u : Tree Nat) :
    limit full ≼ u ↔ ∀ i : StrictInput, descent i.exampleOf.order ≼ u := by
  rw [sameSupremum s gen,strictInputs]

#print axioms proofToClock
#print axioms sameCeiling

-- An operational version with arbitrary state, literal list replies and
-- termination required only on total oracles.
theorem strategyCeiling {s : Stages formula} (gen : KB.Generated formula)
    (A : Addressed.Typed s diagonal) (full : Bool) (u : Tree Nat) :
    limit full ≼ u ↔ ∀ t, ∃ (M : Strategy)
      (h : M.Correct (Addressed.task (A.observe t))), M.rounds M.init (M.accessible h) ≼ u := by
  constructor
  · intro h t
    refine ⟨_,Strategy.evaluatorCorrect _,Tree.trans (Strategy.evaluatorBound _) ?_⟩
    rw [A.projection,← s.factorExact]
    have bound := (sameSupremum s gen full u).mp h
    exact (calibration s (KB.internal (KB.generated gen)) diagonal u).2.2.2.2.1.mp bound _ _ _
  · intro h
    apply (addressedSupremum A gen full u).mpr
    intro t
    obtain ⟨M,ok,le⟩ := h t
    exact ⟨_,M.solved M.init (M.accessible ok) (goal := Addressed.task (A.observe t))
      (fun F _ => ok F),le⟩

#print axioms strategyCeiling

theorem strictCofinality (s : Stages formula) (gen : KB.Generated formula)
    (full : Bool) (t : Tree Nat) :
    Earlier t (limit full) ↔
      ∃ i : StrictInput, Earlier t (descent i.exampleOf.order) := by
  unfold Earlier
  rw [sameCeiling s gen]
  exact ⟨Classical.not_forall.mp,fun ⟨i,h⟩ k => h (k i)⟩

theorem cofinalPointer (s : Stages formula) (gen : KB.Generated formula)
    (full : Bool) (d : Nat) :
    ∃ i : StrictInput, ∃ t : Tree Nat,
      Earlier (Q full d) t ∧ t ≼ cap (s.index i.toInput) false ∧
      Strategy.Exact (path diagonal (bit diagonal) t 0 0) t := by
  obtain ⟨i,h⟩ := (strictCofinality s gen full _).mp (strictLimit full d).2
  exact ⟨i,_,h,cofinal s i.exampleOf,Strategy.exactService (bitSep _) _⟩

#print axioms strictCofinality
#print axioms cofinalPointer
end Aperture
