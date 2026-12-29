import FiniteOrderAnalysis.Internal.ApertureGlassHistory
import FiniteOrderAnalysis.Internal.ApertureGlassLaunch
import FiniteOrderAnalysis.Internal.AperturePaneLocal

/-! A single accepted proof for the width-tagged physical board.
There is one model transition program across all header replies. -/
namespace Aperture.Names.Mixed.Numerics.Glass
open Z3Source Z3Source.Diagram Bridge Formula

noncomputable section
variable {vmax : Nat} {M : Henkin (vmax+3)} {d : NumTm}

abbrev target (M : Henkin (vmax+3)) := cones M (vmax)

def live (M : Henkin (vmax+3)) (d w x k : NumTm) :=
  active (vmax) (BasalColours.val M d) (BasalColours.val M w) (BasalColours.val M x) (BasalColours.val M k)

theorem startActive (m : Pane.Machine.Interface M d) {w : NumTm}
    (e : (target M).child (target M).root d w) :
    live M d w m.data.dot (m.ops.push .launch m.data.nil) := by
  have r : BasalColours.val M w = snoc 0 (BasalColours.val M d) := e.1
  have init := S_inj.mp m.init
  intro t
  rw [r,snoc_cat,cat_zero,valid_at,init]
  rfl

theorem follow {w x k i v : NumTm} (h : live M d w x k)
    (e : (target M).child w i v) :
    ∃ y l, Pane.Machine.next M d x k y l ∧ live M d v y l := by
  obtain ⟨y,l,p,q⟩ := propagate (i:=BasalColours.val M i) (v:=BasalColours.val M v) h e
  refine ⟨raw y,raw l,⟨BasalColours.val M i,?_⟩,?_⟩
  · rw [BasalColours.val_raw,BasalColours.val_raw]; exact p
  · rw [live,BasalColours.val_raw,BasalColours.val_raw]; exact q

def Free (M : Henkin (vmax+3)) (P : NumTm → Prop) (d x k : NumTm) :=
  ∀ w, live M d w x k →
    ¬Basal.Defect (target M) (Basal.Earlier M (Graded.Wide.program (vmax))) P w

theorem freeVisible {P} (p : Basal.Unary M P) (d : NumTm) :
    Glazed.Binary M (Free M P d) := by
  intro Y a x k e z l
  refine Form.every (s := .nat) (F := fun w y => live M d w (x y) (k y) →
    ¬Basal.Defect (target M) (Basal.Earlier M (Graded.Wide.program (vmax))) P w)
    Glazed.numerals (.arr ?_ (Basal.defectVisible (laws M (vmax)) p (e.next _)
      (.fresh _ _)).neg)
  exact seenActive (vmax) (BasalColours.val M d) (e.next _)
    (Term.atom (B := BasalColours.model M) (.fresh _ _)) (Term.atom z.old) (Term.atom l.old)

theorem freeFront {P} (p : Basal.Unary M P) (d : NumTm) :
    Basal.Front (Pane.Machine.next M d) (Free M P d) := by
  intro x k h w e
  apply Basal.coneStep (laws M (vmax)) p
  intro i v a
  obtain ⟨y,l,t,r⟩ := follow (i:=i) (v:=v) e a
  exact h _ _ t v r

theorem terminates (M : Henkin (vmax+3)) :
    Terminates M (Graded.Wide.program (vmax)) := by
  apply Classical.byContradiction
  intro h
  obtain ⟨G,z⟩ := chain.mp h
  have t := laws M (vmax)
  have p : Basal.Unary M (Basal.Image M G) := Basal.imageVisible M G
  have r := Basal.rootDefect t p (Basal.imageDescent z)
  refine Basal.coneStep t p ?_ r
  intro d w e
  let m := Pane.Machine.implementation M d
  have u := m.localRules _ (freeVisible p d) (freeFront p d)
  exact Glazed.launch u m.data.nil w (startActive m e)

theorem jump (vmax : Nat) :
    ∃ q : Pf, infer (Ctx.empty (vmax+3)) q =
      some ⟨[],[WO (Formula.formula (Graded.Wide.program (vmax)))]⟩ :=
  (Names.iffStock _ (by omega)).mpr (fun M => terminates M)


end
end Aperture.Names.Mixed.Numerics.Glass
