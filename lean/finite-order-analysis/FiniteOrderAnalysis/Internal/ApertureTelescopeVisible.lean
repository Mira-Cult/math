import FiniteOrderAnalysis.Internal.ApertureTelescopeTracking

namespace Aperture.Names.Mixed.Telescopic
open Z3Source Z3Source.Diagram
open Height (N Hue)
variable {vmax : Nat} {M : Henkin (vmax+4)} {o : Ops vmax} {Y : Type} {a : Y → Assign.Map} [sol : Solution M o]
  {G T D H A : Store vmax} {d h s t z i j u f l x m : N} {r : Bool} {c : Hue vmax}

theorem formPivot (o : Ops vmax) [s : Solution M o] (d : N)
    {T A : Y → Store vmax} (p : Rich a)
    (t : Fields a (sig vmax) T) (u : Fields a (sig vmax) A) :
    Form M a (fun y => Pivot M o d (T y) (A y)) := by
  refine Form.conj ?_ (Form.finite (F := fun (j : Fin (vmax+1)) y => ∀ X H,
    Cons M (T y) (only j X) H → ∀ v,
      Fiber M (.set (axis j.val)) (A y j.succ) X v ↔ Safe M o H d v) ?_)
  · refine Form.every (s := .nat) numerals (F := fun v y =>
      Member M .nat v (A y (0 : Hue vmax)) ↔ Safe M o (T y) d v) ?_
    exact Form.iff (Form.mem M (fitEnv 0) (.fresh _ _) (u 0).old)
      (visibleSafe (M:=M) (o:=o) d (p.next _) (t.pull (Lift.next _ _)) (.fresh _ _))
  · intro j
    refine Form.every (s := .set (axis j.val)) (fitEnv j.castSucc) (F := fun X y => ∀ H,
      Cons M (T y) (only j X) H → ∀ v, Fiber M (.set (axis j.val)) (A y j.succ) X v ↔
        Safe M o H d v) ?_
    refine Form.forEnvs (a := ext (.set (axis j.val)) a) (F := fun H y =>
      Cons M (T y.2) (only j y.1) H → ∀ v, Fiber M (.set (axis j.val)) (A y.2 j.succ) y.1 v ↔
        Safe M o H d v) ?_
    intro Z b i l H w
    have r := l.rich (p.next _)
    refine Form.arr (Form.extendEnv M ((t.pull (Lift.next _ _)).pull l)
      (onlyFields (j := j) r (l (.fresh _ _))) w) ?_
    refine Form.every (s := .nat) (a := b) numerals (F := fun v z =>
      Fiber M (.set (axis j.val)) (A (i z).2 j.succ) (i z).1 v ↔ Safe M o (H z) d v) ?_
    exact Form.iff (Form.fiber M (s := .set (axis j.val)) (fitEnv j.succ)
      (.old (l (u j.succ).old)) (.old (l (.fresh _ _))) (.fresh _ _))
      (visibleSafe (M:=M) (o:=o) d (r.next _) (w.pull (Lift.next _ _)) (.fresh _ _))

theorem formTop (M : Henkin (vmax+4))
    {T G D : Y → Store vmax} {z : Y → N} (p : Rich a)
    (t : Fields a (sig vmax) T) (g : Fields a (sig vmax) G) (v : Fields a (sig vmax) D)
    (w : Atom a .nat z) :
    Form M a (fun y => ¬Equal M (z y) .zero → ∃ n B K, Equal M (z y) n.succ ∧
      Read M (G y) .zero B ∧ Cons M K B (D y) ∧ Shifts M (T y) K n) := by
  refine Form.arr (Form.eq M numerals w (p _ _)).neg ?_
  refine Form.some (s := .nat) numerals (F := fun n y => ∃ B K, Equal M (z y) n.succ ∧
    Read M (G y) .zero B ∧ Cons M K B (D y) ∧ Shifts M (T y) K n) ?_
  refine Form.someEnvs (a := ext .nat a) (F := fun B y => ∃ K, Equal M (z y.2) y.1.succ ∧
    Read M (G y.2) .zero B ∧ Cons M K B (D y.2) ∧ Shifts M (T y.2) K y.1) ?_
  intro Z b i l B u
  refine Form.someEnvs (a := b) (F := fun K p => Equal M (z (i p).2) (i p).1.succ ∧
    Read M (G (i p).2) .zero (B p) ∧ Cons M K (B p) (D (i p).2) ∧
    Shifts M (T (i p).2) K (i p).1) ?_
  intro W c j r K e
  have f := r.rich (l.rich (p.next _))
  exact Form.conj (Form.eq M numerals (r (l w.old)) (.next (r (l (.fresh _ _)))))
    (Form.conj (Form.readEnv M (((g.pull (Lift.next _ _)).pull l).pull r) (f .nat .zero) (u.pull r))
      (Form.conj (Form.extendEnv M e (u.pull r) (((v.pull (Lift.next _ _)).pull l).pull r))
        (formShifts M (((t.pull (Lift.next _ _)).pull l).pull r) e (r (l (.fresh _ _))))))

theorem formScope (d : N)
    {T G D : Y → Store vmax} {z : Y → N} (p : Rich a)
    (t : Fields a (sig vmax) T) (g : Fields a (sig vmax) G) (v : Fields a (sig vmax) D)
    (w : Atom a .nat z) : Form M a (fun y => Scope M o d (T y) (z y) (G y) (D y)) := by
  have x := Form.someEnvs (M:=M) (a:=a)
    (F := fun A y => Pivot M o d (T y) A ∧ Read M (G y) (z y) A) (by
      intro Z b i l A u
      exact Form.conj (formPivot o d (l.rich p) (t.pull l) u)
        (Form.readEnv M (g.pull l) (l w) u))
  exact (Form.conj x (Form.conj (formShifts M t v w)
    (Form.conj (formBlank M p v g w) (formTop M p t g v w)))).iffOf
      fun _ => ⟨fun ⟨x,y,z,v⟩ => ⟨x,y,z,v⟩,fun q => ⟨q.entry,q.tail,q.blank,q.top⟩⟩

end Aperture.Names.Mixed.Telescopic
