import FiniteOrderAnalysis.Internal.ApertureDiagramTotal

/-! Mixed-sort open parameters. A test needs one actual formula
for the whole family of assignments, not a formula chosen separately
for each answer to a later quantifier. -/
namespace Aperture.Names.Mixed
open Z3Source Z3Source.Diagram
variable {k : Nat} {M : Henkin k} {s t : SortTy} {Y : Type} {a : Y → Assign.Map}

abbrev Ob : SortTy → Type
  | .nat => NumTm
  | .set _ => Nat

def termOf : (s : SortTy) → Ob s → Tm
  | .nat, x => .num x
  | .set b, i => .setVar b i

theorem quoted (s : SortTy) (x : Ob s) : (termOf s x).ty = s := by
  cases s <;> rfl

theorem unpack {u : Tm} (h : u.ty = s) : ∃ x, u = termOf s x := by
  subst s; cases u <;> exact ⟨_,rfl⟩

abbrev base : Unit → Assign.Map := fun _ => Assign.embed Ren.idMap

def ext (s : SortTy) (a : Y → Assign.Map) (p : Ob s × Y) : Assign.Map :=
  Assign.comp (Assign.pick 0 (termOf s p.1)) (Assign.up (a p.2) s)

theorem openAt (a : Y → Assign.Map) (x : Fm) (z : Ob s) (y : Y) :
    Assign.fm (ext s a (z,y)) x =
      (Assign.fm (Assign.up (a y) s) x).subst s 0 (termOf s z) := by
  rw [ext,Assign.fm_comp,Assign.fm_pick (quoted _ _)]

theorem weakAt (a : Y → Assign.Map) (x : Fm) (z : Ob s) (y : Y) :
    Assign.fm (ext s a (z,y)) (x.lift s 0) = Assign.fm (a y) x := by
  rw [openAt,Assign.fm_lift,Assign.cancel (quoted _ _)]

theorem weakTm (a : Y → Assign.Map) (u : Tm) (z : Ob s) (y : Y) :
    Assign.tm (ext s a (z,y)) (u.lift s 0) = Assign.tm (a y) u := by
  exact (Fm.eq.inj (weakAt a (.eq u.ty u u) z y)).2.1

def Atom (a : Y → Assign.Map) (s : SortTy) (f : Y → Ob s) :=
  ∃ u, u.ty = s ∧ ∀ y, Assign.tm (a y) u = termOf s (f y)

def Form (M : Henkin k) (a : Y → Assign.Map) (P : Y → Prop) :=
  ∃ x : Fm, Shape k x ∧ ∀ y, M.truth (Assign.fm (a y) x) ↔ P y

theorem Atom.fresh (s : SortTy) (a : Y → Assign.Map) :
    Atom (ext s a) s Prod.fst := by
  refine ⟨Tm.var0 s,by cases s <;> rfl,fun ⟨z,y⟩ => ?_⟩
  rw [ext,Assign.tm_comp,Assign.all_var0,Assign.tm_pick (quoted _ _)]
  cases s <;> simp [termOf,Tm.var0,Tm.subst,NumTm.subst]

theorem Atom.old {f : Y → Ob t} (d : Atom a t f) :
    Atom (ext s a) t (fun p => f p.2) := by
  obtain ⟨u,e,h⟩ := d
  exact ⟨u.lift s 0,(Ren.lift_ty _ _ _).trans e,fun ⟨z,y⟩ => (weakTm a u z y).trans (h y)⟩

theorem Atom.fixed (s : SortTy) (z : Ob s) : Atom base s (fun _ => z) :=
  ⟨termOf s z,quoted _ _,fun _ => by rw [base,Assign.tm_embed,Ren.id_tm]⟩

theorem Form.old {P : Y → Prop} (d : Form M a P) :
    Form M (ext s a) (fun p => P p.2) := by
  obtain ⟨x,b,t⟩ := d
  refine ⟨x.lift s 0,?_,fun ⟨z,y⟩ => ?_⟩
  · rw [←Assign.fm_bump]; exact b.assign _
  · rw [weakAt]; exact t y

def Same (M : Henkin k) (s : SortTy) (x y : Ob s) := M.truth (.eq s (termOf s x) (termOf s y))
def Member (M : Henkin k) (s : SortTy) (x : Ob s) (A : Nat) :=
  M.truth (.mem s (termOf s x) (.setVar s A))

theorem Form.eq (M : Henkin k) {f g : Y → Ob s} (r : s.level < k)
    (u : Atom a s f) (v : Atom a s g) : Form M a (fun y => Same M s (f y) (g y)) := by
  obtain ⟨x,e,h⟩ := u
  obtain ⟨y,d,w⟩ := v
  exact ⟨.eq s x y,⟨r,e,d⟩,fun z => by rw [Assign.fm,h,w]; rfl⟩

theorem Form.mem (M : Henkin k) {f : Y → Ob s} {g : Y → Nat} (r : s.level+1 < k)
    (u : Atom a s f) (v : Atom a (.set s) g) :
    Form M a (fun y => Member M s (f y) (g y)) := by
  obtain ⟨x,e,h⟩ := u
  obtain ⟨y,d,w⟩ := v
  exact ⟨.mem s x y,⟨r,e,d⟩,fun z => by rw [Assign.fm,h,w]; rfl⟩

end Aperture.Names.Mixed

