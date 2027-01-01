import FiniteOrderAnalysis.HenkinOrderClosure

set_option autoImplicit false

/-! Literal object well-foundedness is preserved by arbitrary unary
primitive-recursive pullback. No injectivity premise is required. -/
namespace FiniteOrderAnalysis.HenkinOrderClosure
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics

theorem imageTerminates (B : Base) (p : PR 2) (f : PR 1)
    (hp : Terminates B.table p) : Terminates B.table (imageRel p f) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨G,c⟩ := chain.mp bad
  obtain ⟨H,hH,hr⟩ := projectTail B G f .zero c.1
  apply (chain.mpr ⟨H,hH,?_⟩) hp
  intro i x y hx hy
  obtain ⟨v,hv,ev⟩ := (hr _ _).mp hx
  obtain ⟨u,hu,eu⟩ := (hr _ _).mp hy
  have step := (relation_iff B _ _ _).mp
    (c.2 _ _ _ hv (moveTime (B:=B) (addNext _ B.enough .zero i) hu))
  rw [imageRelModel] at step
  apply (relation_iff B _ _ _).mpr
  rw [←eu,←ev]
  exact step

theorem imageStock {k : Nat} (hk : 2≤k) (p : PR 2) (f : PR 1)
    (hp : ∃ q : Pf,infer (Ctx.empty k) q=some ⟨[],[WO (formula p)]⟩) :
    ∃ q : Pf,infer (Ctx.empty k) q=some ⟨[],[WO (formula (imageRel p f))]⟩ :=
  (iffStock _ hk).mpr fun M=>imageTerminates ⟨k,hk,M⟩ p f ((iffStock _ hk).mp hp M)

end FiniteOrderAnalysis.HenkinOrderClosure

#print axioms FiniteOrderAnalysis.HenkinOrderClosure.imageStock
