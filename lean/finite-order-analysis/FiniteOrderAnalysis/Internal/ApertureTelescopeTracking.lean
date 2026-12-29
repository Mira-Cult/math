import FiniteOrderAnalysis.Internal.ApertureTelescopeScope
import FiniteOrderAnalysis.Internal.ApertureWideGap
namespace Aperture.Names.Mixed.Telescopic
open Z3Source Z3Source.Diagram
open Height (N Hue)
variable {vmax : Nat} {M : Henkin (vmax+4)} {o : Ops vmax} {Y : Type} {a : Y → Assign.Map}
  {G T D H A : Store vmax} {d h s t z i j u f l x m : N} {r : Bool} {c : Hue vmax}

theorem formMatch (M : Henkin (vmax+4)) (r : Bool)
    {G D : Y → Store vmax} {m : Y → N} (p : Rich a)
    (g : Fields a (sig vmax) G) (d : Fields a (sig vmax) D) (w : Atom a .nat m) :
    Form M a (fun y => Match M (G y) (D y) (m y) r) := by
  refine Form.finite (F := fun c y => ∀ i j, Move M r c (m y) i j → ∀ B,
    See M (G y) c i B ↔ See M (D y) c j B) ?_
  intro c
  refine Form.every (s := .nat) numerals (F := fun i y => ∀ j, Move M r c (m y) i j → ∀ B,
    See M (G y) c i B ↔ See M (D y) c j B) ?_
  refine Form.every (s := .nat) (a := ext .nat a) numerals (F := fun j y =>
    Move M r c (m y.2) y.1 j → ∀ B, See M (G y.2) c y.1 B ↔ See M (D y.2) c j B) ?_
  refine Form.arr (visibleMove M r c ((p.next _).next _) w.old.old (.old (.fresh _ _))
    (.fresh _ _)) ?_
  refine Form.every (s := .set (sig vmax c)) (fitEnv c) (a := ext .nat (ext .nat a))
    (F := fun B y => See M (G y.2.2) c y.2.1 B ↔ See M (D y.2.2) c y.1 B) ?_
  exact Form.iff (Form.row M (fitEnv c) (g c).old.old.old
    (.old (.old (.fresh _ _))) (.fresh _ _))
    (Form.row M (fitEnv c) (d c).old.old.old (.old (.fresh _ _)) (.fresh _ _))

theorem formCompat (M : Henkin (vmax+4)) (r : Bool)
    {G D : Y → Store vmax} {m : Y → N} (p : Rich a)
    (g : Fields a (sig vmax) G) (d : Fields a (sig vmax) D) (w : Atom a .nat m) :
    Form M a (fun y => Compat M (G y) (D y) (m y) r) :=
  (Form.conj (formMatch M r p g d w) (formMatch M (!r) p d g w)).iffOf
    fun _ => ⟨fun e => ⟨e.1,e.2⟩,fun e => ⟨e.fw,e.bw⟩⟩

theorem formBlank (M : Henkin (vmax+4))
    {G D : Y → Store vmax} {z : Y → N} (p : Rich a)
    (g : Fields a (sig vmax) G) (d : Fields a (sig vmax) D) (w : Atom a .nat z) :
    Form M a (fun y => Compat M (G y) (D y) (gapNum M (z y)) false) := by
  have f := Form.some (s := .nat) (M := M) (a := a) numerals
    (F := fun m y => Equal M (gapNum M (z y)) m ∧ Compat M (G y) (D y) m false)
    (Form.conj (visibleGap M (p.next _) w.old (.fresh _ _))
      (formCompat M false (p.next _) (g.pull (Lift.next _ _)) (d.pull (Lift.next _ _))
        (.fresh _ _)))
  refine f.iffOf fun y => ⟨?_,fun t => ⟨_,Equal.refl (by omega) _,t⟩⟩
  rintro ⟨m,e,t⟩
  exact Compat.change (Numerics.Colours.val_eq.mpr e).symm t

theorem formShifts (M : Henkin (vmax+4))
    {G D : Y → Store vmax} {z : Y → N}
    (g : Fields a (sig vmax) G) (d : Fields a (sig vmax) D) (w : Atom a .nat z) :
    Form M a (fun y => Shifts M (G y) (D y) (z y)) := by
  refine Form.finite (F := fun c y => ∀ i B,
    See M (G y) c i B ↔ See M (D y) c (.add i (z y)) B) ?_
  intro c
  refine Form.every (s := .nat) numerals (F := fun i y => ∀ B,
    See M (G y) c i B ↔ See M (D y) c (.add i (z y)) B) ?_
  refine Form.every (s := .set (sig vmax c)) (fitEnv c) (a := ext .nat a)
    (F := fun B y => See M (G y.2) c y.1 B ↔ See M (D y.2) c (.add y.1 (z y.2)) B) ?_
  exact Form.iff (Form.row M (fitEnv c) (g c).old.old (.old (.fresh _ _)) (.fresh _ _))
    (Form.row M (fitEnv c) (d c).old.old (.add (.old (.fresh _ _)) w.old.old) (.fresh _ _))

end Aperture.Names.Mixed.Telescopic
