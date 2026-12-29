import FiniteOrderAnalysis.Internal.ApertureTelescopeSafety

namespace Aperture.Names.Mixed.Telescopic
open Z3Source Z3Source.Diagram
open Height (N Hue)
variable {vmax : Nat} {M : Henkin (vmax+4)} {o : Ops vmax} {data : Data vmax} {Y : Type} {a : Y → Assign.Map} [sol : Solution M o]
  {G T D H A : Store vmax} {d h s t z i j u f l x m : N} {r : Bool} {c : Hue vmax}

def Pool (M : Henkin (vmax+4)) (o : Ops vmax) [Solution M o] (G : Store vmax) (d : N) (l : N) :=
  ∀ x, o.inPool l x → Safe M o G d x

def Ground (o : Ops vmax) (u : N) := o.endM u ∨
  ∃ f, o.gate u f ∧ ∀ x l, Done o (.ask f) x l

def Builds (M : Henkin (vmax+4)) (o : Ops vmax) [Solution M o] (d : N) (n : N) :=
  ∀ G l x, Pool M o G d l → Good o (.build n l) x (Safe M o G d)

def Loops (M : Henkin (vmax+4)) (o : Ops vmax) [Solution M o] (d : N) (n : N) :=
  ∀ G f x, Safe M o G d f → Safe M o G d x → Good o (.loop n f) x (Safe M o G d)

theorem visiblePool (b : Visible M o data) (d : N) {G : Y → Store vmax} {l : Y → N}
    (p : Rich a) (w : Fields a (sig vmax) G) (v : Atom a .nat l) :
    Form M a (fun y => Pool M o (G y) d (l y)) := by
  refine Form.every (s := .nat) (F := fun x y =>
    o.inPool (l y) x → Safe M o (G y) d x) numerals ?_
  exact Form.arr (b.pool (p.next _) v.old (.fresh _ _))
    (visibleSafe (M:=M) (o:=o) d (p.next _) (w.pull (Lift.next _ _)) (.fresh _ _))

omit sol in
theorem visibleGround (b : Visible M o data) : Test M .nat (Ground o) := by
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


theorem visibleGood (b : Visible M o data) (d : N)
    {G : Y → Store vmax} {x : Y → N} {op : Y → Act} (p : Rich a)
    (u : Fields a (sig vmax) G)
    (m : Form M (ext .nat a) (fun t => Done o (op t.2) (x t.2) t.1)) :
    Form M a (fun y => Good o (op y) (x y) (Safe M o (G y) d)) := by
  refine Form.every (s := .nat) (F := fun l y =>
    (∀ z, Safe M o (G y) d z → o.run z l) → Done o (op y) (x y) l) numerals
    (.arr ?_ m)
  refine Form.every (s := .nat) (a := ext .nat a) (F := fun z t =>
    Safe M o (G t.2) d z → o.run z t.1) numerals ?_
  have r := (p.next .nat).next .nat
  exact Form.arr (visibleSafe (M:=M) (o:=o) d r ((u.pull (Lift.next _ _)).pull (Lift.next _ _)) (.fresh _ _))
    (b.run r (.fresh _ _) (.old (.fresh _ _)))

theorem visibleBuilds (b : Visible M o data) (d : N) : Test M .nat (Builds M o d) := by
  refine Form.forEnvs (a := ext .nat base) (F := fun G t => ∀ l x, Pool M o G d l →
    Good o (.build t.1 l) x (Safe M o G d)) ?_
  intro Z a j e G w
  refine Form.every (s := .nat) (F := fun l z => ∀ x, Pool M o (G z) d l →
    Good o (.build (j z).1 l) x (Safe M o (G z) d)) numerals ?_
  refine Form.every (s := .nat) (a := ext .nat a) (F := fun x t =>
    Pool M o (G t.2) d t.1 → Good o (.build (j t.2).1 t.1) x (Safe M o (G t.2) d))
    numerals ?_
  have r := ((e.rich (root.next _)).next .nat).next .nat
  have u := (w.pull (Lift.next _ .nat)).pull (Lift.next _ .nat)
  exact Form.arr (visiblePool b d r u (.old (.fresh _ _)))
    (visibleGood b d (x := Prod.fst) (op := fun t => .build (j t.2.2).1 t.2.1) r u
      (@b.build _ (ext .nat (ext .nat (ext .nat a))) (fun q => (j q.2.2.2).1) (fun q => q.2.2.1)
        (fun q => q.2.1) Prod.fst (r.next .nat) (.old (.old (.old (e (.fresh _ _)))))
        (.old (.old (.fresh _ _))) (.old (.fresh _ _)) (.fresh _ _)))

theorem visibleLoops (b : Visible M o data) (d : N) : Test M .nat (Loops M o d) := by
  refine Form.forEnvs (a := ext .nat base) (F := fun G t => ∀ f x, Safe M o G d f → Safe M o G d x →
    Good o (.loop t.1 f) x (Safe M o G d)) ?_
  intro Z a j e G w
  refine Form.every (s := .nat) (F := fun f z => ∀ x, Safe M o (G z) d f → Safe M o (G z) d x →
    Good o (.loop (j z).1 f) x (Safe M o (G z) d)) numerals ?_
  refine Form.every (s := .nat) (a := ext .nat a) (F := fun x t =>
    Safe M o (G t.2) d t.1 → Safe M o (G t.2) d x →
    Good o (.loop (j t.2).1 t.1) x (Safe M o (G t.2) d)) numerals ?_
  have r := ((e.rich (root.next _)).next .nat).next .nat
  have u := (w.pull (Lift.next _ .nat)).pull (Lift.next _ .nat)
  exact Form.arr (visibleSafe (M:=M) (o:=o) d r u (.old (.fresh _ _)))
    (.arr (visibleSafe (M:=M) (o:=o) d r u (.fresh _ _))
      (visibleGood b d (x := Prod.fst) (op := fun t => .loop (j t.2.2).1 t.2.1) r u
        (@b.loop _ (ext .nat (ext .nat (ext .nat a))) (fun q => (j q.2.2.2).1) (fun q => q.2.2.1)
        (fun q => q.2.1) Prod.fst (r.next .nat) (.old (.old (.old (e (.fresh _ _)))))
        (.old (.old (.fresh _ _))) (.old (.fresh _ _)) (.fresh _ _))))

theorem buildInduction (b : Visible M o data) (p : Builds M o d .zero)
    (q : ∀ i, Builds M o d i → Builds M o d i.succ) : ∀ i, Builds M o d i :=
  Test.induct (by omega) (visibleBuilds b d) p q

theorem loopInduction (b : Visible M o data) (p : Loops M o d .zero)
    (q : ∀ i, Loops M o d i → Loops M o d i.succ) : ∀ i, Loops M o d i :=
  Test.induct (by omega) (visibleLoops b d) p q

end Aperture.Names.Mixed.Telescopic
