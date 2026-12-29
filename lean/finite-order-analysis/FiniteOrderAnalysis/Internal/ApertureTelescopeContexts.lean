import FiniteOrderAnalysis.Internal.ApertureTelescopeStages
import FiniteOrderAnalysis.Internal.AperturePackedTableContextDecls

/-! Environments use only the lower sorts. The last, higher coordinate
of the ambient calculus is reserved for the semantic table. -/
namespace Aperture.Names.Mixed.Telescopic
open Z3Source Z3Source.Diagram
open Height (N Hue)
variable {vmax : Nat}

open Height (Apply shownApply)
abbrev Store (r : Nat) := Vector (r+1)
abbrev sig (r : Nat) := sorts (r+1)
variable {M : Henkin (vmax+4)} {Y : Type} {a : Y → Assign.Map}
  {o : Ops vmax} {A : Data vmax}

declare_packed_context_operations (vmax+1) (vmax+4)

def Selected (M : Henkin (vmax+4)) (G : Store vmax) (c : Hue vmax) (i u : N) : Prop :=
  Fin.cases (Fiber M .nat (G (0 : Hue vmax)) u i)
    (fun j => Apply M (axis j.val) (G j.castSucc) (G j.succ) i u) c

theorem showSelection (M : Henkin (vmax+4)) {G : Y → Store vmax} {i u : Y → N} (c : Hue vmax)
    (w : Fields a (sig vmax) G) (v : Atom a .nat i) (e : Atom a .nat u) :
    Form M a (fun y => Selected M (G y) c (i y) (u y)) := by
  cases c using Fin.cases with
  | zero => exact Form.fiber M (s := .nat) (by change 1 < vmax+4; omega) (w (0 : Hue vmax)) e v
  | succ j =>
    exact shownApply M (s := axis j.val) (fitEnv j.succ) (w j.castSucc) (w j.succ) v e

def Atoms (M : Henkin (vmax+4)) (o : Ops vmax) (G : Store vmax) (f : N) :=
  ∀ c i u, o.atom c f i u → Selected M G c i u

theorem visibleAtoms (b : Visible M o A) {G : Y → Store vmax} {f : Y → N}
    (p : Rich a) (w : Fields a (sig vmax) G) (v : Atom a .nat f) :
    Form M a (fun y => Atoms M o (G y) (f y)) := by
  refine Form.finite (F := fun c y => ∀ i u, o.atom c (f y) i u → Selected M (G y) c i u) ?_
  intro c
  refine Form.every (s := .nat) (F := fun i y =>
    ∀ u, o.atom c (f y) i u → Selected M (G y) c i u) numerals ?_
  refine Form.every (s := .nat) (a := ext .nat a) (F := fun u t =>
    o.atom c (f t.2) t.1 u → Selected M (G t.2) c t.1 u) numerals ?_
  exact Form.arr (b.atoms c ((p.next _).next _) v.old.old (.old (.fresh _ _)) (.fresh _ _))
    (showSelection M c ((w.pull (Lift.next _ _)).pull (Lift.next _ _)) (.old (.fresh _ _)) (.fresh _ _))


end Aperture.Names.Mixed.Telescopic
