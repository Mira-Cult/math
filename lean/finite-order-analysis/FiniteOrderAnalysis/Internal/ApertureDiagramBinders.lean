import FiniteOrderAnalysis.Internal.ApertureDiagramOpen

/-! Closing a definable parameter test under a binder extends the
assignment at its own sort. -/
namespace Aperture.Names.Mixed
open Z3Source Z3Source.Diagram
variable {k : Nat} {M : Henkin k} {s t : SortTy} {Y : Type} {a : Y → Assign.Map}

namespace Form
variable {P Q : Y → Prop}

theorem iffOf (h : Form M a P) (b : ∀ y, P y ↔ Q y) : Form M a Q := by
  obtain ⟨x,e,w⟩ := h
  exact ⟨x,e,fun y => (w y).trans (b y)⟩

theorem neg (h : Form M a P) : Form M a (fun y => ¬P y) := by
  obtain ⟨x,e,w⟩ := h
  exact ⟨.neg x,e,fun y => Says.neg (x := Assign.fm (a y) x)
    (fun _ => w y) (Shape.ready (x := .neg _) (e.assign _))⟩

theorem conj (h : Form M a P) (d : Form M a Q) : Form M a (fun y => P y ∧ Q y) := by
  obtain ⟨x,e,w⟩ := h
  obtain ⟨z,b,l⟩ := d
  refine ⟨.and x z,⟨e,b⟩,fun y => ?_⟩
  exact Says.conj (x := Assign.fm (a y) x) (y := Assign.fm (a y) z)
    (fun _ => w y) (fun _ => l y) (Shape.ready ⟨e.assign _,b.assign _⟩)

theorem arr (h : Form M a P) (d : Form M a Q) : Form M a (fun y => P y → Q y) := by
  obtain ⟨x,e,w⟩ := h
  obtain ⟨z,b,l⟩ := d
  refine ⟨.imp x z,⟨e,b⟩,fun y => ?_⟩
  exact Says.arr (x := Assign.fm (a y) x) (y := Assign.fm (a y) z)
    (fun _ => w y) (fun _ => l y) (Shape.ready ⟨e.assign _,b.assign _⟩)

theorem disj (h : Form M a P) (d : Form M a Q) : Form M a (fun y => P y ∨ Q y) := by
  obtain ⟨x,e,w⟩ := h
  obtain ⟨z,b,l⟩ := d
  refine ⟨.or x z,⟨e,b⟩,fun y => ?_⟩
  have r : Shape k (Assign.fm (a y) (.or x z)) :=
    Shape.assign (x := .or x z) ⟨e,b⟩ _
  obtain ⟨_,u,s⟩ := r.ready
  simp only [Assign.fm,Fm.wf,Bool.and_eq_true] at s ⊢
  rw [(M.laws u).disj s.1 s.2,w,l]

theorem iff (h : Form M a P) (d : Form M a Q) : Form M a (fun y => P y ↔ Q y) :=
  ((h.arr d).conj (d.arr h)).iffOf fun _ =>
    ⟨fun p => ⟨p.1,p.2⟩, fun p => ⟨p.mp,p.mpr⟩⟩

theorem every (r : s.level < k) {F : Ob s → Y → Prop}
    (h : Form M (ext s a) (fun p => F p.1 p.2)) : Form M a (fun y => ∀ z, F z y) := by
  obtain ⟨x,e,w⟩ := h
  refine ⟨.all s x,⟨r,e⟩,fun y => ?_⟩
  have q : Shape k (Assign.fm (a y) (.all s x)) :=
    Shape.assign (x := .all s x) ⟨r,e⟩ _
  obtain ⟨_,u,t⟩ := q.ready
  simp only [Assign.fm,Fm.wf,Bool.and_eq_true] at t ⊢
  rw [M.forallLaw u t.1 t.2]
  have l (z : Ob s) := w (z,y)
  simp only [openAt] at l
  constructor
  · exact fun f z => (l z).mp (f _ (quoted s z))
  · intro f v d
    obtain ⟨z,rfl⟩ := unpack d
    exact (l z).mpr (f z)

theorem some (r : s.level < k) {F : Ob s → Y → Prop}
    (h : Form M (ext s a) (fun p => F p.1 p.2)) : Form M a (fun y => ∃ z, F z y) := by
  refine (Form.every r (F := fun z y => ¬F z y) h.neg).neg.iffOf fun y => ?_
  exact ⟨Classical.not_forall_not.mp,Classical.not_forall_not.mpr⟩

end Form
end Aperture.Names.Mixed

