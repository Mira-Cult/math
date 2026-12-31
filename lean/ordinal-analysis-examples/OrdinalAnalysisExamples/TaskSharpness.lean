import Mathlib.SetTheory.Ordinal.Family
import OrdinalAnalysis.Strategies
import OrdinalAnalysis.Calibration
import OrdinalAnalysis.Capability.Calibration

/-! The actual reading problem determines the admissible strategies and
transcript tree. A task-level lower bound ranges over all correct
strategies, rather than the outputs of a nominated compiler. -/
set_option autoImplicit false
namespace OrdinalAnalysisExamples.TaskSharpness
open OrdinalAnalysis Ordinal
noncomputable section

def CofinalBelow {I : Type} (r : I→Ordinal.{0}) (Λ : Ordinal.{0}) : Prop :=
  (∀ i,r i<Λ) ∧ ∀ ξ<Λ,∃ i,ξ≤r i

/-- The bound follows from a decreasing label on actual transcript
edges and the independently specified query-tree rank recursion. -/
theorem rankBelowLabel {P : ReadingProblem}
    {r : P.Strategy→P.Transcript→Ordinal.{0}}
    (ranks : Capability.Strategy.StrategyRanks P (·≤·) (·+1) r)
    (S : P.Strategy) (correct : P.Correct S) (label : P.Transcript→Ordinal.{0})
    (decrease : ∀ child parent, P.step S child parent → label child<label parent) :
    ∀ t,r S t≤label t := by
  intro t
  induction t using (ranks.wf S correct).induction with
  | h t ih =>
    apply ((ranks.exact S correct).exact t (label t)).mpr
    intro child edge
    exact le_trans (add_le_add (ih child edge) (le_refl _))
      (Order.add_one_le_iff.mpr (decrease child t edge))

/-- Every intervening family has a cofinal range, with individual
values strictly below the exact same ceiling. -/
theorem sharpnessFromTask {A Proof : Type}
    (P : A→ReadingProblem) (admitted : A→Prop)
    (problem : Proof→A)
    (r : (a : A)→(P a).Strategy→(P a).Transcript→Ordinal.{0})
    (compiler : (p : Proof)→(P (problem p)).Strategy)
    (sound : ∀ p,(P (problem p)).Correct (compiler p))
    (input : ∀ a,admitted a→∃ p,problem p=a)
    (finer bound : Proof→Ordinal.{0}) (Λ : Ordinal.{0})
    (refinement : ∀ p,r (problem p) (compiler p) []≤finer p)
    (budget : ∀ p,finer p≤bound p)
    (below : ∀ p,bound p<Λ)
    (force : ∀ ξ<Λ,∃ a,admitted a ∧
      ∀ S : (P a).Strategy,(P a).Correct S→ξ≤r a S []) :
    CofinalBelow (fun p=>r (problem p) (compiler p) []) Λ ∧
      CofinalBelow finer Λ ∧ CofinalBelow bound Λ := by
  have base : CofinalBelow (fun p=>r (problem p) (compiler p) []) Λ := by
    constructor
    · intro p
      exact lt_of_le_of_lt (le_trans (refinement p) (budget p)) (below p)
    · intro ξ hξ
      obtain ⟨a,ha,hforce⟩:=force ξ hξ
      obtain ⟨p,hp⟩:=input a ha
      subst a
      exact ⟨p,hforce _ (sound p)⟩
  refine ⟨base,⟨fun p=>lt_of_le_of_lt (budget p) (below p),?_⟩,⟨below,?_⟩⟩
  · intro ξ hξ
    obtain ⟨p,hp⟩:=base.2 ξ hξ
    exact ⟨p,le_trans hp (refinement p)⟩
  · intro ξ hξ
    obtain ⟨p,hp⟩:=base.2 ξ hξ
    exact ⟨p,le_trans hp (le_trans (refinement p) (budget p))⟩

/-- The limit hypothesis matters: a cofinal range in an open successor
cut need not have that successor as its least upper bound. -/
theorem exactCalibration {I : Type} {r : I→Ordinal.{0}} {Λ : Ordinal.{0}}
    (H : CofinalBelow r Λ) (limit : ∀ ξ<Λ,ξ+1<Λ) :
    Capability.Calibration.SupremumCalibration (·≤·) r Λ := by
  constructor
  intro u
  constructor
  · intro h i
    exact le_trans (H.1 i).le h
  · intro upper
    by_contra! h
    obtain ⟨i,hi⟩:=H.2 (u+1) (limit u h)
    exact (not_le_of_gt (lt_add_one u)) (le_trans hi (upper i))

theorem exactSupremum {I : Type} {r : I→Ordinal.{0}} {Λ : Ordinal.{0}}
    (H : CofinalBelow r Λ) (limit : ∀ ξ<Λ,ξ+1<Λ) :
    (⨆ i,r i)=Λ := by
  apply le_antisymm
  · exact Ordinal.iSup_le (fun i=>(H.1 i).le)
  · exact ((exactCalibration H limit).exact _).mpr (Ordinal.le_iSup r)

/-- In particular the actual decreasing initial labels suffice, without
assuming separately that the compiled strategy rank fits them. -/
theorem sharpnessFromDecreasingLabels {A Proof : Type}
    (P : A→ReadingProblem) (admitted : A→Prop)
    (problem : Proof→A)
    (r : (a : A)→(P a).Strategy→(P a).Transcript→Ordinal.{0})
    (ranks : ∀ a,Capability.Strategy.StrategyRanks (P a) (·≤·) (·+1) (r a))
    (compiler : (p : Proof)→(P (problem p)).Strategy)
    (sound : ∀ p,(P (problem p)).Correct (compiler p))
    (input : ∀ a,admitted a→∃ p,problem p=a)
    (label : (p : Proof)→(P (problem p)).Transcript→Ordinal.{0}) (Λ : Ordinal.{0})
    (decrease : ∀ p child parent,(P (problem p)).step (compiler p) child parent→label p child<label p parent)
    (below : ∀ p,label p []<Λ)
    (force : ∀ ξ<Λ,∃ a,admitted a ∧
      ∀ S : (P a).Strategy,(P a).Correct S→ξ≤r a S []) :
    CofinalBelow (fun p=>r (problem p) (compiler p) []) Λ ∧
      CofinalBelow (fun p=>label p []) Λ := by
  have h:=sharpnessFromTask P admitted problem r compiler sound input
    (fun p=>r (problem p) (compiler p) []) (fun p=>label p []) Λ
    (fun _=>le_refl _) (fun p=>rankBelowLabel (ranks (problem p)) (compiler p) (sound p) (label p) (decrease p) [])
    below force
  exact ⟨h.1,h.2.2⟩

#print axioms rankBelowLabel
#print axioms sharpnessFromTask
#print axioms exactCalibration
#print axioms exactSupremum
#print axioms sharpnessFromDecreasingLabels
end
end OrdinalAnalysisExamples.TaskSharpness
