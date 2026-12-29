import FiniteOrderAnalysis.Internal.ApertureHeightWalk
import FiniteOrderAnalysis.Internal.ApertureDiagramStandard

/-! Consequences of the operational and order law tests. The
hypothesis here is implementation on *model* numbers, not an
external result about standard digits and finite histories. -/
namespace Aperture.Names.Mixed.Height
open Z3Source Z3Source.Diagram
open Bridge
variable {vmax : Nat}
variable {M : Henkin (vmax+3)} {p : PR 2} {G : Nat} {d : Nat}

def Image (M : Henkin (vmax+3)) (G : Nat) (x : N) :=
  ∃ i, M.truth (record G i x)

def Earlier (M : Henkin (vmax+3)) (p : PR 2) (y x : N) :=
  M.truth (relation p y x)

theorem imageVisible (M : Henkin (vmax+3)) (G : Nat) : Unary M (Image M G) := by
  intro Y a x e h
  refine Form.some (s := .nat) (F := fun i z => M.truth (record G i (x z))) numerals ?_
  exact Form.mem M (s := .nat) (by change 1 < vmax+3; omega)
    (Atom.pair (.fresh _ _) h.old) ((e .real G).old)

theorem earlierVisible (M : Henkin (vmax+3)) (p : PR 2) : Binary M (Earlier M p) := by
  intro Y a y x _ h l
  let args : Y → Formula.Terms 2 := fun z =>
    Formula.terms (y z) (Formula.terms (x z) Fin.elim0)
  refine Form.graph M (by omega) p (xs := args) ?_ (.next (.zero _))
  intro i
  cases i using Fin.cases with
  | zero => exact h
  | succ i =>
    cases i using Fin.cases with
    | zero => exact l
    | succ i => exact Fin.elim0 i

theorem imageDescent (h : Chain M p G) : Descent (Earlier M p) (Image M G) := by
  obtain ⟨x,e⟩ := h.1.1 .zero
  refine ⟨⟨x,.zero,e⟩,?_⟩
  rintro y ⟨i,z⟩
  obtain ⟨u,t⟩ := h.1.1 i.succ
  exact ⟨u,⟨i.succ,t⟩,h.2 i y u z t⟩

def Interprets (M : Henkin (vmax+3)) (p : PR 2) (d : Nat) :=
  ∃ T, OrderLaws M T (Earlier M p) ∧ Starts M T d T.root

theorem terminates (u : Interprets M p d) : Terminates M p := by
  obtain ⟨_,t,j⟩ := u
  apply Classical.byContradiction
  intro h
  obtain ⟨G,z⟩ := chain.mp h
  exact noDefect t (imageVisible M G) j (imageDescent z)

theorem stockProof (u : ∀ M : Henkin (vmax+3), Interprets M p d) :
    ∃ q : Pf, infer (Ctx.empty (vmax+3)) q = some ⟨[],[WO (Formula.formula p)]⟩ :=
  (Names.iffStock p (by omega)).mpr (fun M => terminates (u M))

end Aperture.Names.Mixed.Height
