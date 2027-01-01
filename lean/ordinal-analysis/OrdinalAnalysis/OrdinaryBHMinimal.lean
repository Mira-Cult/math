import OrdinalAnalysis.OrdinaryBHEmbedding
import OrdinalAnalysis.OrdinaryBHImage

/-! The minimal ordinary collapse on a well-ordered ambient domain.
The target is abstract here; the countable-ordinal construction is a
separate instance supplying the closure witnesses. -/
set_option autoImplicit false
namespace OrdinalAnalysis.OrdinaryBH
universe u
open Capability.Operator
variable {F G : OrderFunctor.{u}} {S : FiniteSupport F} {SG : FiniteSupport G}
variable {A B : RelationalOrder.{u}}

/-- A least point of a nonempty predicate on an arbitrary well-founded
strict relation. No decidability or numerical enrollment is involved. -/
theorem existsLeast {α : Type u} {r : α→α→Prop} (hw : WellFounded r)
    (P : α→Prop) (hn : ∃ a,P a) : ∃ a, P a ∧ ∀ b, r b a → ¬ P b := by
  classical
  obtain ⟨a,ha⟩ := hn
  induction hw.apply a with
  | intro a _ ih =>
    by_cases h : ∃ b, r b a ∧ P b
    · obtain ⟨b,hb,hP⟩ := h
      exact ih b hb hP
    · exact ⟨a,ha,fun b hb hp=>h ⟨b,hb,hp⟩⟩

/-- A candidate bound for a point given its already defined predecessor values. -/
def Bound (S : FiniteSupport F) (B : RelationalOrder.{u}) (a : (F.obj B).Carrier)
    (f : ∀ b, (F.obj B).lt b a → B.Carrier) (δ : B.Carrier) : Prop :=
  (∀ x, x ∈ S.support B a → B.lt x δ) ∧
  ∀ b (h : (F.obj B).lt b a), (∀ x, x ∈ S.support B b → B.lt x δ) → B.lt (f b h) δ

/-- An available collapse takes the least candidate bound at each point. -/
structure MinimalCollapse (S : FiniteSupport F) (B : RelationalOrder.{u}) extends Collapse S B where
  least : ∀ a δ, Bound S B a (fun b _ => theta b) δ → theta a=δ ∨ B.lt (theta a) δ

namespace MinimalCollapse
variable (C : MinimalCollapse S B)

/-- The defining candidate condition is satisfied by the chosen value. -/
theorem candidate (a : (F.obj B).Carrier) : Bound S B a (fun b _ => C.theta b) (C.theta a) :=
  ⟨C.supportBelow a,fun b hb => C.compareBelow b a hb⟩

/-- Only the two BH inequalities are needed for injectivity. -/
theorem thetaInjective : Function.Injective C.theta := by
  intro a b he
  rcases (F.obj B).total a b with h|h|h
  · exact h
  · have hc := C.compareBelow a b h (fun x hx => he ▸ C.supportBelow a x hx)
    exact False.elim (B.irrefl _ (he ▸ hc))
  · have hc := C.compareBelow b a h (fun x hx => he.symm ▸ C.supportBelow b x hx)
    exact False.elim (B.irrefl _ (he ▸ hc))

/-- The exact comparison is the ordinary BH law. -/
theorem thetaCompare (a b : (F.obj B).Carrier) : B.lt (C.theta a) (C.theta b) ↔
    ((F.obj B).lt a b ∧ ∀ x, x ∈ S.support B a → B.lt x (C.theta b)) ∨
      ∃ x, x ∈ S.support B b ∧ (C.theta a=x ∨ B.lt (C.theta a) x) := by
  classical
  constructor
  · intro h
    rcases (F.obj B).total a b with e|e|e
    · subst b; exact False.elim (B.irrefl _ h)
    · exact Or.inl ⟨e,fun x hx=>B.trans _ _ _ (C.supportBelow a x hx) h⟩
    · by_cases hs : ∀ x, x ∈ S.support B b → B.lt x (C.theta a)
      · exact False.elim (B.irrefl _ (B.trans _ _ _ h (C.compareBelow b a e hs)))
      · have hex : ∃ x, x ∈ S.support B b ∧ ¬ B.lt x (C.theta a) :=
          Classical.byContradiction (fun hn => hs (fun x hx => Classical.byContradiction (fun h => hn ⟨x,hx,h⟩)))
        obtain ⟨x,hx,hn⟩ := hex
        rcases B.total (C.theta a) x with k|k|k
        · exact Or.inr ⟨x,hx,Or.inl k⟩
        · exact Or.inr ⟨x,hx,Or.inr k⟩
        · exact False.elim (hn k)
  · rintro (⟨h,hs⟩|⟨x,hx,e|e⟩)
    · exact C.compareBelow a b h hs
    · exact e.symm ▸ C.supportBelow b x hx
    · exact B.trans _ _ _ e (C.supportBelow b x hx)

/-- Least boundary lemma: the collapse-closed range of a genuinely
exhaustive finite syntax is an initial segment of the ambient order. -/
theorem initial (T : Syntax S A) (onto : Function.Surjective T.label)
    (hB : WellFounded B.lt) (hFB : WellFounded (F.obj B).lt) :
    (T.embed C.toCollapse).InitialImage := by
  classical
  let e := T.embed C.toCollapse
  let P : B.Carrier→Prop := fun x=>∃ t,e.embed t=x
  intro t y hy
  change P y
  apply Classical.byContradiction
  intro hn
  obtain ⟨δ, hδ, hmin⟩ := existsLeast hB (fun x=>¬P x) ⟨y,hn⟩
  have below (x : B.Carrier) (hx : B.lt x δ) : P x := by
    exact Classical.byContradiction (hmin x hx)
  have δt : B.lt δ (e.embed t) := by
    rcases B.total δ y with rfl|h|h
    · exact hy
    · exact B.trans _ _ _ h hy
    · exact False.elim (hmin y h hn)
  have ex : ∃ a : Nat, ∃ t : A.Carrier, T.size t=a ∧ ¬B.lt (e.embed t) δ :=
    ⟨T.size t,t,rfl,fun h=>B.irrefl _ (B.trans _ _ _ h δt)⟩
  obtain ⟨n,⟨u,hu,hu'⟩,hnmin⟩ := existsLeast Nat.lt_wfRel.wf
    (fun n=>∃ t : A.Carrier,T.size t=n ∧ ¬B.lt (e.embed t) δ) ex
  let arg := (F.map e).embed (T.label u)
  have harg : (∀ x, x ∈ S.support B arg → B.lt x δ) ∧ ¬B.lt (C.theta arg) δ := by
    constructor
    · intro x hx
      obtain ⟨v,hv,rfl⟩ := (S.natural e (T.label u) _).mp hx
      apply Classical.byContradiction
      intro hh
      exact hnmin (T.size v) (hu ▸ T.smaller u v hv) ⟨v,rfl,hh⟩
    · have eval := T.embedEval C.toCollapse u
      change e.embed u = C.theta arg at eval
      exact eval ▸ hu'
  obtain ⟨b, hb, hmb⟩ := existsLeast hFB
    (fun b => (∀ x, x∈S.support B b → B.lt x δ) ∧ ¬B.lt (C.theta b) δ) ⟨arg,harg⟩
  have bd : Bound S B b (fun v _=>C.theta v) δ := by
    refine ⟨hb.1,?_⟩
    intro v hv hs
    apply Classical.byContradiction
    intro h
    exact hmb v hv ⟨hs,h⟩
  have eq : C.theta b=δ := (C.least b δ bd).resolve_right hb.2
  have closed := T.imageClosed C.toCollapse onto
  have hP : P (C.theta b) := closed b (fun x hx=>below x (hb.1 x hx))
  exact hδ (eq ▸ hP)

/-- Two least collapses on the same ambient domain agree by induction on
the trace order. -/
theorem uniqueness (D : MinimalCollapse S B) (hFB : WellFounded (F.obj B).lt) :
    ∀ a, C.theta a=D.theta a := by
  intro a
  induction hFB.apply a with
  | intro a _ ih =>
    have cd : Bound S B a (fun b _=>C.theta b) (D.theta a) := by
      refine ⟨D.supportBelow a,?_⟩
      intro b hb h
      change B.lt (C.theta b) (D.theta a)
      rw [ih b hb]
      exact D.compareBelow b a hb h
    have dc : Bound S B a (fun b _=>D.theta b) (C.theta a) := by
      refine ⟨C.supportBelow a,?_⟩
      intro b hb h
      change B.lt (D.theta b) (C.theta a)
      rw [← ih b hb]
      exact C.compareBelow b a hb h
    rcases C.least a _ cd with h|h
    · exact h
    · rcases D.least a _ dc with e|e
      · exact e.symm
      · exact False.elim (B.irrefl _ (B.trans _ _ _ h e))

/-- The ordinary minimal collapse commutes with an actual initial natural
embedding. Support equality is obtained from the existing exact range
and naturality theorem, and need not identify support lists literally. -/
theorem commute (D : MinimalCollapse SG B) (j : FunctorEmbedding F G)
    (hj : (j.component B).InitialImage) (hFB : WellFounded (F.obj B).lt) :
    ∀ a, D.theta ((j.component B).embed a)=C.theta a := by
  intro a
  induction hFB.apply a with
  | intro a _ ih =>
    have cd : Bound SG B ((j.component B).embed a) (fun b _=>D.theta b) (C.theta a) := by
      refine ⟨fun x hx=>C.supportBelow a x ((j.support_exact S SG B a x).mp hx),?_⟩
      intro b hb hs
      obtain ⟨v,rfl⟩ := hj _ _ hb
      have hv := ((j.component B).exact v a).mp hb
      change B.lt (D.theta ((j.component B).embed v)) (C.theta a)
      rw [ih v hv]
      exact C.compareBelow v a hv (fun x hx=>hs x ((j.support_exact S SG B v x).mpr hx))
    have dc : Bound S B a (fun b _=>C.theta b) (D.theta ((j.component B).embed a)) := by
      refine ⟨fun x hx=>D.supportBelow _ _ ((j.support_exact S SG B a x).mpr hx),?_⟩
      intro v hv hs
      change B.lt (C.theta v) (D.theta ((j.component B).embed a))
      rw [←ih v hv]
      exact D.compareBelow _ _ (((j.component B).exact v a).mpr hv)
        (fun x hx=>hs x ((j.support_exact S SG B v x).mp hx))
    rcases D.least _ _ cd with h|h
    · exact h
    · rcases C.least _ _ dc with e|e
      · exact e.symm
      · exact False.elim (B.irrefl _ (B.trans _ _ _ h e))

/-- The nonempty-candidate condition for arbitrary predecessor assignments
is the only extra existence input to the well-founded recursive collapse. -/
def Feasible (S : FiniteSupport F) (B : RelationalOrder.{u}) : Prop :=
  ∀ a : (F.obj B).Carrier, ∀ f : ∀ b, (F.obj B).lt b a → B.Carrier,
    ∃ δ, Bound S B a f δ

section Recursion
variable (S) (B)
variable (hB : WellFounded B.lt) (hFB : WellFounded (F.obj B).lt) (feas : Feasible S B)

noncomputable def leastBound (a : (F.obj B).Carrier) (f : ∀ b, (F.obj B).lt b a → B.Carrier) : B.Carrier :=
  Classical.choose (existsLeast hB (Bound S B a f) (feas a f))

theorem leastBound_spec (a : (F.obj B).Carrier) (f : ∀ b, (F.obj B).lt b a → B.Carrier) :
    Bound S B a f (leastBound S B hB feas a f) ∧ ∀ δ, B.lt δ (leastBound S B hB feas a f) → ¬Bound S B a f δ :=
  Classical.choose_spec (existsLeast hB (Bound S B a f) (feas a f))

noncomputable def thetaRec : (F.obj B).Carrier → B.Carrier :=
  hFB.fix (fun a f => leastBound S B hB feas a f)

theorem thetaRec_eq (a : (F.obj B).Carrier) :
    thetaRec S B hB hFB feas a=leastBound S B hB feas a (fun b _=>thetaRec S B hB hFB feas b) :=
  WellFounded.fix_eq hFB (fun a f=>leastBound S B hB feas a f) a

theorem thetaRec_bound (a : (F.obj B).Carrier) :
    Bound S B a (fun b _=>thetaRec S B hB hFB feas b) (thetaRec S B hB hFB feas a) := by
  have he := thetaRec_eq S B hB hFB feas a
  exact he.symm ▸ (leastBound_spec S B hB feas a _).1

noncomputable def ofFeasible : MinimalCollapse S B where
  theta := thetaRec S B hB hFB feas
  supportBelow := fun a => (thetaRec_bound S B hB hFB feas a).1
  compareBelow := fun a b h => (thetaRec_bound S B hB hFB feas b).2 a h
  least := by
    intro a δ h
    rcases B.total (thetaRec S B hB hFB feas a) δ with e|e|e
    · exact Or.inl e
    · exact Or.inr e
    · exfalso
      have en := thetaRec_eq S B hB hFB feas a
      exact (leastBound_spec S B hB feas a _).2 δ (en ▸ e) h

end Recursion

end MinimalCollapse
namespace Syntax

/-- An embedding obeying the constructor evaluation law is uniquely the
canonical evaluation, by induction on finite size and actual support. -/
theorem evaluationUnique (T : Syntax S A) (C : Collapse S B) (e : RelationalEmbedding A B)
    (h : ∀ a,e.embed a=C.theta ((F.map e).embed (T.label a))) : e=T.embed C := by
  apply RelationalEmbedding.extensional
  intro a
  generalize ha : T.size a=n
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    rw [h a, T.embedEval C a]
    congr 1
    exact S.map_agree e (T.embed C) (T.label a) (fun b hb=>ih _ (ha ▸ T.smaller a b hb) b rfl)

/-- The induced trace-label translation preserves the *actual ordinary
value*, not merely the comparison or an upper-bound ordinal. -/
theorem minimalEvaluationCommutes {X : RelationalOrder.{u}}
    (T : Syntax S A) (U : Syntax SG X) (C : MinimalCollapse S B) (D : MinimalCollapse SG B)
    (j : FunctorEmbedding F G) (hs : PreservesSupport j S SG) (onto : Function.Surjective U.label)
    (hj : (j.component B).InitialImage) (hFB : WellFounded (F.obj B).lt) :
    RelationalEmbedding.comp (T.induced U j hs onto) (U.embed D.toCollapse)=T.embed C.toCollapse := by
  let m := T.induced U j hs onto
  let e := RelationalEmbedding.comp m (U.embed D.toCollapse)
  apply T.evaluationUnique C.toCollapse e
  intro a
  change (U.embed D.toCollapse).embed (m.embed a) = C.theta ((F.map e).embed (T.label a))
  rw [U.embedEval D.toCollapse (m.embed a)]
  change D.theta ((G.map (U.embed D.toCollapse)).embed (U.label (m.embed a))) = _
  rw [show U.label (m.embed a) = (j.component X).embed ((F.map m).embed (T.label a)) from T.inducedLabel U j hs onto a,
    ←j.natural,←F.composition]
  exact C.commute D j hj hFB _

end Syntax

end OrdinalAnalysis.OrdinaryBH

#print axioms OrdinalAnalysis.OrdinaryBH.MinimalCollapse.thetaCompare
#print axioms OrdinalAnalysis.OrdinaryBH.MinimalCollapse.initial
#print axioms OrdinalAnalysis.OrdinaryBH.MinimalCollapse.commute
#print axioms OrdinalAnalysis.OrdinaryBH.MinimalCollapse.ofFeasible

#print axioms OrdinalAnalysis.OrdinaryBH.Syntax.evaluationUnique
#print axioms OrdinalAnalysis.OrdinaryBH.Syntax.minimalEvaluationCommutes
