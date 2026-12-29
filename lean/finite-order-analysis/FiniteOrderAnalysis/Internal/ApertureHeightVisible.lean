import FiniteOrderAnalysis.Internal.ApertureHeightBoard

/-! For each fixed guard index the safety relation has a formula using
no higher sorts. In contrast its Build and Loop indices are variable
model times; induction will range over all of them. -/
namespace Aperture.Names.Mixed.Height
open Z3Source Z3Source.Diagram
variable {vmax : Nat}
variable {M : Henkin (vmax+3)} {o : Ops vmax} {Y : Type} {a : Y → Assign.Map}
  {G T D H A : Store vmax} {d h s t z : Nat} {i j u f l x : N} {r : Bool} {c : Hue vmax} {m : Link}

theorem visibleSafe (b : Visible M o) (h : Nat) {G : Y → Store vmax} {f : Y → N}
    (p : Rich a) (w : Fields a (signature (vmax+3)) G) (v : Atom a .nat f) :
    Form M a (fun y => Safe M o (G y) h (f y)) := by
  induction h generalizing Y with
  | zero => exact visibleAtoms b p w v
  | succ h ih =>
    have good {Z : Type} {s : Z → Assign.Map} {H : Z → Store vmax}
        {x : Z → N} {op : Z → Act} (t : Rich s) (u : Fields s (signature (vmax+3)) H)
        (m : Form M (ext .nat s) (fun q => Done o (op q.2) (x q.2) q.1)) :
        Form M s (fun z => Good o (op z) (x z) (Safe M o (H z) h)) := by
      refine Form.every (s := .nat) (F := fun l z =>
        (∀ y, Safe M o (H z) h y → o.run y l) → Done o (op z) (x z) l) numerals
        (.arr ?_ m)
      refine Form.every (s := .nat) (a := ext .nat s) (F := fun y q =>
        Safe M o (H q.2) h y → o.run y q.1) numerals ?_
      have r := (t.next .nat).next .nat
      exact Form.arr (ih r ((u.pull (Lift.next _ _)).pull (Lift.next _ _)) (.fresh _ _))
        (b.run r (.fresh _ _) (.old (.fresh _ _)))
    refine Form.conj (visibleAtoms b p w v) (.conj ?_ ?_)
    · refine Form.every (s := .nat) (F := fun x y =>
        Safe M o (G y) h x → Good o (.call (f y)) x (Safe M o (G y) h)) numerals ?_
      have e := p.next .nat
      have r := w.pull (Lift.next a .nat)
      exact Form.arr (ih e r (.fresh _ _))
        (good (x := Prod.fst) (op := fun q => .call (f q.2)) e r
          (b.call (e.next _) v.old.old (.old (.fresh _ _)) (.fresh _ _)))
    · refine Form.forSlots (F := fun A y => ∀ H,
        Cons M (G y) A H → Good o .opening (f y) (Safe M o H h)) ?_
      intro Z s i u A t
      refine Form.forSlots (a := s) (F := fun H z =>
        Cons M (G (i z)) (A z) H → Good o .opening (f (i z)) (Safe M o H h)) ?_
      intro W m j b' H l
      have e := b'.rich (u.rich p)
      exact Form.arr (Form.extend M ((w.pull u).pull b') (t.pull b') l)
        (good (x := fun q => f (i (j q))) (op := fun _ => .opening) e l
          (b.opening (e.next _) (.old (b' (u v))) (.fresh _ _)))

theorem visiblePool (b : Visible M o) (d : Nat) {G : Y → Store vmax} {l : Y → N}
    (p : Rich a) (w : Fields a (signature (vmax+3)) G) (v : Atom a .nat l) :
    Form M a (fun y => Pool M o (G y) d (l y)) := by
  refine Form.every (s := .nat) (F := fun x y =>
    o.inPool (l y) x → Safe M o (G y) d x) numerals ?_
  exact Form.arr (b.pool (p.next _) v.old (.fresh _ _))
    (visibleSafe b d (p.next _) (w.pull (Lift.next _ _)) (.fresh _ _))

theorem visibleGround (b : Visible M o) : Test M .nat (Ground o) := by
  have r := root.next .nat
  refine Form.disj (b.endM r (.fresh _ _)) ?_
  refine Form.some (s := .nat) (a := ext .nat base) (F := fun f q =>
    o.gate q.1 f ∧ ∀ x l, Done o (.ask f) x l) numerals ?_
  refine Form.conj (b.gate (r.next _) (.old (.fresh _ _)) (.fresh _ _)) ?_
  refine Form.every (s := .nat) (a := ext .nat (ext .nat base)) (F := fun x q =>
    ∀ l, Done o (.ask q.1) x l) numerals ?_
  refine Form.every (s := .nat) (a := ext .nat (ext .nat (ext .nat base))) (F := fun l q =>
    Done o (.ask q.2.1) q.1 l) numerals ?_
  exact b.ask (((r.next _).next _).next _) (.old (.old (.fresh _ _))) (.old (.fresh _ _)) (.fresh _ _)


end Aperture.Names.Mixed.Height
