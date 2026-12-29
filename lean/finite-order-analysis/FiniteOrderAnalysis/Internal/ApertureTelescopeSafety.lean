import FiniteOrderAnalysis.Internal.ApertureTelescopeContexts

/-! Construct an actual full safety table. Contravariant recursion
in the arrow case rules out a naive least-fixed-point definition. -/
namespace Aperture.Names.Mixed.Telescopic
open Z3Source Z3Source.Diagram
open Height (N Hue)
variable {vmax : Nat}

variable {M : Henkin (vmax+4)} {o : Ops vmax} {A : Data vmax}

def Layer (M : Henkin (vmax+4)) (o : Ops vmax) (L : Relation (vmax+1))
    (G : Store vmax) (f : N) :=
  Atoms M o G f ∧
    (∀ x, L G x → Good o (.call f) x (L G)) ∧
    (∀ B H, Cons M G B H → Good o .opening f (L H))

theorem seenLayer (b : Visible M o A) :
    Family M (fun R => Layer M o (Hold M R)) := by
  intro Y a t G f p h w v
  have good {Z : Type} {s : Z → Assign.Map} {H : Z → Store vmax}
      {R : Z → Nat} {x : Z → N} {op : Z → Act} (r : Rich s) (u : Fields s (sig vmax) H)
      (l : Atom s (codeTy (vmax+1)) R)
      (m : Form M (ext .nat s) (fun q => Done o (op q.2) (x q.2) q.1)) :
      Form M s (fun z => Good o (op z) (x z) (Hold M (R z) (H z))) := by
    refine Form.every (s := .nat) (F := fun k z =>
      (∀ y, Hold M (R z) (H z) y → o.run y k) → Done o (op z) (x z) k) numerals
      (.arr ?_ m)
    refine Form.every (s := .nat) (a := ext .nat s) (F := fun y q =>
      Hold M (R q.2) (H q.2) y → o.run y q.1) numerals ?_
    have e := (r.next .nat).next .nat
    exact Form.arr (hasHold M e l.old.old ((u.pull (Lift.next _ _)).pull (Lift.next _ _)) (.fresh _ _))
      (b.run e (.fresh _ _) (.old (.fresh _ _)))
  refine Form.conj (visibleAtoms b p w v) (.conj ?_ ?_)
  · refine Form.every (s := .nat) (F := fun x y =>
      Hold M (t y) (G y) x → Good o (.call (f y)) x (Hold M (t y) (G y))) numerals ?_
    have e := p.next .nat
    have r := w.pull (Lift.next a .nat)
    exact Form.arr (hasHold M e h.old r (.fresh _ _))
      (good (x := Prod.fst) (op := fun q => .call (f q.2)) e r h.old
        (b.call (e.next _) v.old.old (.old (.fresh _ _)) (.fresh _ _)))
  · refine Form.forEnvs (F := fun X y => ∀ H,
      Cons M (G y) X H → Good o .opening (f y) (Hold M (t y) H)) ?_
    intro Z s i u X l
    refine Form.forEnvs (a := s) (F := fun H z =>
      Cons M (G (i z)) (X z) H → Good o .opening (f (i z)) (Hold M (t (i z)) H)) ?_
    intro W m j b' H g
    have e := b'.rich (u.rich p)
    exact Form.arr (Form.extendEnv M ((w.pull u).pull b') (l.pull b') g)
      (good (x := fun q => f (i (j q))) (op := fun _ => .opening) e g (b' (u h))
        (b.opening (e.next _) (.old (b' (u v))) (.fresh _ _)))

class Solution (M : Henkin (vmax+4)) (o : Ops vmax) where
  atDepth : Table (vmax+1)
  known : Known M atDepth
  zero : ∀ G f, atDepth G .zero f ↔ Atoms M o G f
  succ : ∀ G h f, atDepth G h.succ f ↔ Layer M o (fun H => atDepth H h) G f

theorem solution (b : Visible M o A) : Nonempty (Solution M o) := by
  have v : Regular M (Atoms M o) := fun p u w => visibleAtoms b p u w
  obtain ⟨S,s,h,q⟩ := tabulate (F := fun R => Layer M o (Hold M R)) v (seenLayer b)
  refine ⟨S,s,h,?_⟩
  intro G i f
  obtain ⟨r,l,u⟩ := q i
  have t : (fun H => S H i) = Hold M r := funext fun H => funext fun x => propext (l H x)
  rw [t]; exact u G f

abbrev Safe (M : Henkin (vmax+4)) (o : Ops vmax) [Solution M o] := Solution.atDepth M o

theorem visibleSafe [sol : Solution M o] (h : N) {Y : Type} {a : Y → Assign.Map}
    {G : Y → Store vmax} {f : Y → N} (p : Rich a) (w : Fields a (sig vmax) G) (v : Atom a .nat f) :
    Form M a (fun y => Safe M o (G y) h (f y)) :=
  sol.known p w (p .nat h) v

end Aperture.Names.Mixed.Telescopic
