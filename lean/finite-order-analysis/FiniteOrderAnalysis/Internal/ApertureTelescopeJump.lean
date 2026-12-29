import FiniteOrderAnalysis.Internal.ApertureTelescopeHistory
import FiniteOrderAnalysis.Internal.ApertureTelescopeLaunch
import FiniteOrderAnalysis.Internal.ApertureWideLocal

/-! A single accepted proof for the width-tagged physical board.
There is one model transition program across all header replies. -/
namespace Aperture.Names.Mixed.Numerics.Telescope
open Z3Source Z3Source.Diagram Bridge Formula

noncomputable section
variable {vmax : Nat} {M : Henkin (vmax+4)} {d : NumTm}

abbrev target (M : Henkin (vmax+4)) := cones M (vmax+1)

def live (M : Henkin (vmax+4)) (d w x k : NumTm) :=
  active (vmax+1) (Colours.val M d) (Colours.val M w) (Colours.val M x) (Colours.val M k)

theorem startActive (m : Width.Machine.Interface M d) {w : NumTm}
    (e : (target M).child (target M).root d w) :
    live M d w m.data.dot (m.ops.push .launch m.data.nil) := by
  have r : Colours.val M w = snoc 0 (Colours.val M d) := e.1
  have init := S_inj.mp m.init
  intro t
  rw [r,snoc_cat,cat_zero,valid_at,init]
  rfl

theorem follow {w x k i v : NumTm} (h : live M d w x k)
    (e : (target M).child w i v) :
    ∃ y l, Width.Machine.next M d x k y l ∧ live M d v y l := by
  obtain ⟨y,l,p,q⟩ := propagate (i:=Colours.val M i) (v:=Colours.val M v) h e
  refine ⟨raw y,raw l,⟨Colours.val M i,?_⟩,?_⟩
  · rw [Colours.val_raw,Colours.val_raw]; exact p
  · rw [live,Colours.val_raw,Colours.val_raw]; exact q

def Free (M : Henkin (vmax+4)) (P : NumTm → Prop) (d x k : NumTm) :=
  ∀ w, live M d w x k →
    ¬Height.Defect (target M) (Height.Earlier M (Graded.Wide.program (vmax+1))) P w

theorem freeVisible {P} (p : Height.Unary M P) (d : NumTm) :
    Telescopic.Binary M (Free M P d) := by
  intro Y a x k e z l
  refine Form.every (s := .nat) (F := fun w y => live M d w (x y) (k y) →
    ¬Height.Defect (target M) (Height.Earlier M (Graded.Wide.program (vmax+1))) P w)
    Telescopic.numerals (.arr ?_ (Height.defectVisible (laws M (vmax+1)) p (e.next _)
      (.fresh _ _)).neg)
  exact seenActive (vmax+1) (Colours.val M d) (e.next _)
    (Term.atom (B := Colours.model M) (.fresh _ _)) (Term.atom z.old) (Term.atom l.old)

theorem freeFront {P} (p : Height.Unary M P) (d : NumTm) :
    Height.Front (Width.Machine.next M d) (Free M P d) := by
  intro x k h w e
  apply Height.coneStep (laws M (vmax+1)) p
  intro i v a
  obtain ⟨y,l,t,r⟩ := follow (i:=i) (v:=v) e a
  exact h _ _ t v r

theorem terminates (M : Henkin (vmax+4)) :
    Terminates M (Graded.Wide.program (vmax+1)) := by
  apply Classical.byContradiction
  intro h
  obtain ⟨G,z⟩ := chain.mp h
  have t := laws M (vmax+1)
  have p : Height.Unary M (Height.Image M G) := Height.imageVisible M G
  have r := Height.rootDefect t p (Height.imageDescent z)
  refine Height.coneStep t p ?_ r
  intro d w e
  let m := Width.Machine.implementation M d
  have u := m.localRules _ (freeVisible p d) (freeFront p d)
  exact Telescopic.launch u m.data.nil w (startActive m e)

theorem jump (vmax : Nat) :
    ∃ q : Pf, infer (Ctx.empty (vmax+4)) q =
      some ⟨[],[WO (Formula.formula (Graded.Wide.program (vmax+1)))]⟩ :=
  (Names.iffStock _ (by omega)).mpr (fun M => terminates M)


end
end Aperture.Names.Mixed.Numerics.Telescope
