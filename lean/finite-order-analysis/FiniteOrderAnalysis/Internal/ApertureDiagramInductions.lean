import FiniteOrderAnalysis.Internal.ApertureDiagramVisible

/-! Exact two induction predicates needed for the unbounded build
tickets and numeral replies. There is no induction over the size
of an externally materialized stack or over standard answers only. -/
namespace Aperture.Names.Mixed.Board
open Z3Source Z3Source.Diagram
variable {M : Henkin 3} {o : Ops} {Y : Type} {a : Y → Assign.Map}
  {G T D H A : Store} {d h s t z : Nat} {i j u f l x : N} {r c : Bool} {m : Link}

theorem visibleGood (b : Visible M o) (d : Nat)
    {G : Y → Store} {x : Y → N} {op : Y → Act} (p : Rich a)
    (u : Fields a (signature 3) G)
    (m : Form M (ext .nat a) (fun t => Done o (op t.2) (x t.2) t.1)) :
    Form M a (fun y => Good o (op y) (x y) (Safe M o (G y) d)) := by
  refine Form.every (s := .nat) (F := fun l y =>
    (∀ z, Safe M o (G y) d z → o.run z l) → Done o (op y) (x y) l) (by decide)
    (.arr ?_ m)
  refine Form.every (s := .nat) (a := ext .nat a) (F := fun z t =>
    Safe M o (G t.2) d z → o.run z t.1) (by decide) ?_
  have r := (p.next .nat).next .nat
  exact Form.arr (visibleSafe b d r ((u.pull (Lift.next _ _)).pull (Lift.next _ _)) (.fresh _ _))
    (b.run r (.fresh _ _) (.old (.fresh _ _)))

theorem visibleBuilds (b : Visible M o) (d : Nat) : Test M .nat (Builds M o d) := by
  refine Form.forSlots (a := ext .nat base) (F := fun G t => ∀ l x, Pool M o G d l →
    Good o (.build t.1 l) x (Safe M o G d)) ?_
  intro Z a j e G w
  refine Form.every (s := .nat) (F := fun l z => ∀ x, Pool M o (G z) d l →
    Good o (.build (j z).1 l) x (Safe M o (G z) d)) (by decide) ?_
  refine Form.every (s := .nat) (a := ext .nat a) (F := fun x t =>
    Pool M o (G t.2) d t.1 → Good o (.build (j t.2).1 t.1) x (Safe M o (G t.2) d))
    (by decide) ?_
  have r := ((e.rich (root.next _)).next .nat).next .nat
  have u := (w.pull (Lift.next _ .nat)).pull (Lift.next _ .nat)
  exact Form.arr (visiblePool b d r u (.old (.fresh _ _)))
    (visibleGood b d (x := Prod.fst) (op := fun t => .build (j t.2.2).1 t.2.1) r u
      (b.build (a := ext .nat (ext .nat (ext .nat a))) (x := fun q => (j q.2.2.2).1) (z := fun q => q.2.2.1)
        (w := fun q => q.2.1) (t := Prod.fst) (r.next .nat) (.old (.old (.old (e (.fresh _ _)))))
        (.old (.old (.fresh _ _))) (.old (.fresh _ _)) (.fresh _ _)))

theorem visibleLoops (b : Visible M o) (d : Nat) : Test M .nat (Loops M o d) := by
  refine Form.forSlots (a := ext .nat base) (F := fun G t => ∀ f x, Safe M o G d f → Safe M o G d x →
    Good o (.loop t.1 f) x (Safe M o G d)) ?_
  intro Z a j e G w
  refine Form.every (s := .nat) (F := fun f z => ∀ x, Safe M o (G z) d f → Safe M o (G z) d x →
    Good o (.loop (j z).1 f) x (Safe M o (G z) d)) (by decide) ?_
  refine Form.every (s := .nat) (a := ext .nat a) (F := fun x t =>
    Safe M o (G t.2) d t.1 → Safe M o (G t.2) d x →
    Good o (.loop (j t.2).1 t.1) x (Safe M o (G t.2) d)) (by decide) ?_
  have r := ((e.rich (root.next _)).next .nat).next .nat
  have u := (w.pull (Lift.next _ .nat)).pull (Lift.next _ .nat)
  exact Form.arr (visibleSafe b d r u (.old (.fresh _ _)))
    (.arr (visibleSafe b d r u (.fresh _ _))
      (visibleGood b d (x := Prod.fst) (op := fun t => .loop (j t.2.2).1 t.2.1) r u
        (b.loop (a := ext .nat (ext .nat (ext .nat a))) (x := fun q => (j q.2.2.2).1) (z := fun q => q.2.2.1)
        (w := fun q => q.2.1) (t := Prod.fst) (r.next .nat) (.old (.old (.old (e (.fresh _ _)))))
        (.old (.old (.fresh _ _))) (.old (.fresh _ _)) (.fresh _ _))))

theorem buildInduction (b : Visible M o) (p : Builds M o d .zero)
    (q : ∀ i, Builds M o d i → Builds M o d i.succ) : ∀ i, Builds M o d i :=
  Test.induct (by decide) (visibleBuilds b d) p q

theorem loopInduction (b : Visible M o) (p : Loops M o d .zero)
    (q : ∀ i, Loops M o d i → Loops M o d i.succ) : ∀ i, Loops M o d i :=
  Test.induct (by decide) (visibleLoops b d) p q

end Aperture.Names.Mixed.Board
