import LaverEmbeddingPeriods.UltraCollapse

/-! Łoś for all de Bruijn formulas on the collapsed ultrapower.
No internal satisfaction predicate is used. -/
set_option autoImplicit false
open LaverCopy.SetImage
namespace LaverCopy.Traces.Cumulative.Power
universe u v w

variable {I : Type v} {V : Type u} {m : Rel V} {d : V → V → V}
    {B M D S T x y z : V} {U : (I → Prop) → Prop}

variable {c : Rep m B I → V}

theorem Ultra.congr (u : Ultra U) {P Q : I → Prop}
    (h : ∀ i, P i ↔ Q i) : U P ↔ U Q :=
  ⟨fun p => u.up p (fun i => (h i).mp),fun q => u.up q (fun i => (h i).mpr)⟩

def atIndex (σ : Nat → Rep m B I) (i : I) := fun k => (σ k i).val
def atQuot (c : Rep m B I → V) (σ : Nat → Rep m B I) := fun k => c (σ k)

theorem QuotientLaw.allReps (q : QuotientLaw m B U M c) (p : V → Prop) :
    (∀ a, m a M → p a) ↔ (∀ f, p (c f)) := by
  refine ⟨fun h f => h _ (q.member f),?_⟩
  intro h a ha
  obtain ⟨f,rfl⟩ := (q.all _).mp ha
  exact h f

theorem QuotientLaw.someRep (q : QuotientLaw m B U M c) (p : V → Prop) :
    (∃ a, m a M ∧ p a) ↔ (∃ f, p (c f)) := by
  refine ⟨?_,fun ⟨f,h⟩ => ⟨c f,q.member f,h⟩⟩
  rintro ⟨a,ha,h⟩
  obtain ⟨f,rfl⟩ := (q.all _).mp ha
  exact ⟨f,h⟩

theorem QuotientLaw.los (q : QuotientLaw m B U M c) (u : Ultra U)
    (base : Idx m B) (p : Form) (σ : Nat → Rep m B I) :
    Sat m M (atQuot c σ) p ↔ U (fun i => Sat m B (atIndex σ i) p) := by
  induction p generalizing σ with
  | mem i j => exact q.below (σ i) (σ j)
  | eq i j => exact q.same (σ i) (σ j)
  | and p r h k => exact (and_congr (h σ) (k σ)).trans u.meet_iff.symm
  | or p r h k => exact (or_congr (h σ) (k σ)).trans u.join_iff.symm
  | imp p r h k => exact (imp_congr (h σ) (k σ)).trans u.imply_iff.symm
  | bi p r h k => exact (iff_congr (h σ) (k σ)).trans u.bi_iff.symm
  | all p h | ex p h =>
    let R := fun i (x : Idx m B) => Sat m B (push x.val (atIndex σ i)) p
    have lift (g : Rep m B I) :
        Sat m M (push (c g) (atQuot c σ)) p ↔ U (fun i => R i (g i)) := by
      have a : atQuot c (push g σ)=push (c g) (atQuot c σ) := by
        funext j
        cases j <;> rfl
      have b (i : I) : atIndex (push g σ) i=push (g i).val (atIndex σ i) := by
        funext j
        cases j <;> rfl
      rw [←a,h]
      apply u.congr
      intro i
      rw [b]
    simp only [Sat]
    first
    | refine (q.allReps _).trans ((forall_congr' lift).trans
        ((u.all_iff base R).trans (u.congr ?_)))
      intro i
      exact ⟨fun f x xb => f ⟨x,xb⟩,fun f x => f _ x.property⟩
    | refine (q.someRep _).trans ((exists_congr lift).trans
        ((u.exists_iff base R).trans (u.congr ?_)))
      intro i
      exact ⟨fun ⟨x,h⟩ => ⟨x.val,x.property,h⟩,fun ⟨x,xb,h⟩ => ⟨⟨x,xb⟩,h⟩⟩

noncomputable def constantRep (I : Type v) (base : Idx m B) (x : V) : Rep m B I := by
  classical
  exact fun _ => if h : m x B then ⟨x,h⟩ else base

theorem constantRep_at (base : Idx m B) (hx : m x B) (i : I) :
    (constantRep I base x i).val=x := by
  unfold constantRep
  rw [dite_eq_left hx]

noncomputable def embed (c : Rep m B I → V) (base : Idx m B) (x : V) :=
  c (constantRep I base x)

theorem QuotientLaw.elementary (q : QuotientLaw m B U M c) (u : Ultra U)
    (base : Idx m B) : Elementary m B M (embed c base) := by
  refine ⟨fun x _ => q.member (constantRep I base x),?_⟩
  intro p σ val
  let σ' := fun i => constantRep I base (σ i)
  have same (i : I) : atIndex σ' i=σ :=
    funext fun j => constantRep_at base (val j) i
  refine (q.los u base p σ').trans ?_ |>.symm
  refine (u.congr (Q:=fun _ => Sat m B σ p) ?_).trans u.constant
  intro i
  rw [same]

#print axioms QuotientLaw.los
#print axioms QuotientLaw.elementary
#check QuotientLaw.los
#check QuotientLaw.elementary

end LaverCopy.Traces.Cumulative.Power
