import FiniteOrderAnalysis.Internal.ApertureTelescopeInductions

namespace Aperture.Names.Mixed.Telescopic
open Z3Source Z3Source.Diagram
open Height (N Hue)
variable {vmax : Nat} {M : Henkin (vmax+4)} {o : Ops vmax} {Y : Type} {a : Y → Assign.Map} {j : Fin (vmax+1)} [sol : Solution M o]
  {G T D H A : Store vmax} {d h s t z i u f l x m : N} {r : Bool} {c : Hue vmax}

open Height (Apply)

def Identical (M : Henkin (vmax+4)) (G D : Store vmax) :=
  ∀ j i B, Row M (sig vmax j) (G j) i B ↔ Row M (sig vmax j) (D j) i B

theorem Identical.refl (M : Henkin (vmax+4)) (G : Store vmax) : Identical M G G :=
  fun _ _ _ => Iff.rfl

theorem Identical.symm (h : Identical M G D) : Identical M D G :=
  fun j i B => (h j i B).symm

theorem equivalentHead {K : Store vmax}
    (p : Cons M G A H) (q : Cons M G A K) : Identical M H K := by
  intro j i B
  let s := sig vmax j
  let P (n : N) := Row M s (H j) n B ↔ Row M s (K j) n B
  have seen : Test M .nat P := Form.iff
    (Form.row M (fitEnv j) (.old (.fixed (.set s) (H j))) (.fresh _ _) (.old (.fixed (.set s) B)))
    (Form.row M (fitEnv j) (.old (.fixed (.set s) (K j))) (.fresh _ _) (.old (.fixed (.set s) B)))
  apply Test.induct (by omega) seen _ _ i
  · constructor
    · intro h
      exact Row.retarget (fitEnv j) (q j).1 (Row.unique (fitEnv j) (p j).1 h)
    · intro h
      exact Row.retarget (fitEnv j) (p j).1 (Row.unique (fitEnv j) (q j).1 h)
  · intro n _
    exact ((p j).2 n B).trans ((q j).2 n B).symm

theorem Identical.cons (l : Identical M G D) (p : Cons M G A H) : Cons M D A H :=
  fun j => ⟨(p j).1, fun n B => ((p j).2 n B).trans (l j n B)⟩

theorem Identical.selected (l : Identical M G D) (c : Hue vmax) (i u : N) :
    Selected M G c i u ↔ Selected M D c i u := by
  cases c using Fin.cases with
  | zero =>
    obtain ⟨A,e⟩ := reading M G i
    exact ((e (0 : Hue vmax)) u).trans (((l (0 : Hue vmax) i _).mp (e (0 : Hue vmax)) u).symm)
  | succ j =>
    change Apply M (axis j.val) (G j.castSucc) (G j.succ) i u ↔
      Apply M (axis j.val) (D j.castSucc) (D j.succ) i u
    exact exists_congr fun _ => and_congr (l j.castSucc .zero _)
      (exists_congr fun _ => and_congr (l j.succ i _) Iff.rfl)

theorem Identical.safe (l : Identical M G D) (h : N) :
    Safe M o G h = Safe M o D h := by
  have eq : Atoms M o G = Atoms M o D := by
    funext f; apply propext
    exact forall_congr' fun c => forall_congr' fun i => forall_congr' fun u =>
      imp_congr_right fun _ => l.selected c i u
  let P (n : N) := ∀ f, Safe M o G n f ↔ Safe M o D n f
  have v : Test M .nat P := by
    refine Form.every (s := .nat) (a := ext .nat base) (F := fun f q =>
      Safe M o G q.1 f ↔ Safe M o D q.1 f) numerals ?_
    have u := (root.next .nat).next .nat
    exact Form.iff (sol.known u (Fields.fixed u _ G) (.old (.fresh _ _)) (.fresh _ _))
      (sol.known u (Fields.fixed u _ D) (.old (.fresh _ _)) (.fresh _ _))
  suffices P h from funext fun x => propext (this x)
  apply Test.induct (by omega) v _ _ h
  · intro f
    exact (sol.zero G f).trans (eq ▸ (sol.zero D f).symm)
  · intro n ih f
    have e : Safe M o G n = Safe M o D n := funext fun x => propext (ih x)
    refine (sol.succ G n f).trans (Iff.trans ?_ (sol.succ D n f).symm)
    change Layer M o (fun H => Safe M o H n) G f ↔ Layer M o (fun H => Safe M o H n) D f
    unfold Layer
    change Atoms M o G f ∧ (∀ x, Safe M o G n x → Good o (.call f) x (Safe M o G n)) ∧ _ ↔
      Atoms M o D f ∧ (∀ x, Safe M o D n x → Good o (.call f) x (Safe M o D n)) ∧ _
    rw [eq,e]
    apply and_congr Iff.rfl
    apply and_congr Iff.rfl
    exact forall_congr' fun A => forall_congr' fun H =>
      imp_congr_left (⟨l.cons,l.symm.cons⟩ : Cons M G A H ↔ Cons M D A H)

def only (j : Fin (vmax+1)) (X : Nat) : Store vmax :=
  fun c => if c = j.castSucc then X else 0

theorem onlyHere (j : Fin (vmax+1)) (X : Nat) : only j X j.castSucc = X := by
  simp [only]

theorem onlyFields {X : Y → Nat} (h : Rich a) (v : Atom a (.set (axis j.val)) X) :
    Fields a (sig vmax) (fun y => only j (X y)) := by
  intro i
  by_cases e : i = j.castSucc
  · subst i
    simp only [onlyHere]
    exact v
  · simp only [only, ite_eq_right e]
    exact h _ _

def Section (M : Henkin (vmax+4)) (o : Ops vmax) [Solution M o] (d : N) (G : Store vmax)
    (j : Fin (vmax+1)) (X : Nat) (u : N) :=
  ∃ H, Cons M G (only j X) H ∧ Safe M o H d u

theorem sectionVisible (d : N) (G : Store vmax) (j : Fin (vmax+1)) :
    Uniform M (.set (axis j.val)) (Section M o d G j) := by
  intro Y a X u p x v
  refine Form.someEnvs (F := fun H y =>
    Cons M G (only j (X y)) H ∧ Safe M o H d (u y)) ?_
  intro Z s t e H w
  have r := e.rich p
  exact Form.conj
    (Form.extendEnv M (Fields.fixed r _ G) (onlyFields (j := j) r (e x)) w)
    (visibleSafe (M:=M) (o:=o) d r w (e v))

theorem sectionAt {X : Nat} (h : Cons M G (only j X) H) :
    Section M o d G j X u ↔ Safe M o H d u := by
  refine ⟨?_,fun z => ⟨H,h,z⟩⟩
  rintro ⟨T,t,v⟩
  rw [←(equivalentHead t h).safe (o:=o) d]; exact v

def Pivot (M : Henkin (vmax+4)) (o : Ops vmax) [Solution M o] (d : N) (G A : Store vmax) :=
  (∀ u, Member M .nat u (A (0 : Hue vmax)) ↔ Safe M o G d u) ∧
    ∀ (j : Fin (vmax+1)) X H, Cons M G (only j X) H → ∀ u,
      Fiber M (.set (axis j.val)) (A j.succ) X u ↔ Safe M o H d u

theorem pivot (d : N) (G : Store vmax) :
    ∃ A, Pivot M o d G A := by
  have v : Test M .nat (Safe M o G d) := visibleSafe (M:=M) (o:=o) d (root.next .nat)
    (Fields.fixed (root.next .nat) _ G) (.fresh _ _)
  obtain ⟨X,x⟩ := Test.comprehension (by change 1 < vmax+4; omega) v
  obtain ⟨B,w⟩ := bundle (m := vmax+1)
    (R := fun j F => ∀ Y u, Fiber M (.set (axis j.val)) F Y u ↔ Section M o d G j Y u)
    (fun j => by
      obtain ⟨F,l,_⟩ := Uniform.graph (sectionVisible (M:=M) (o:=o) d G j) (by omega)
        (fitEnv j.succ)
      exact ⟨F,l⟩)
  exact ⟨Bridge.cons X B,x,fun j Y _ h u => (w j Y u).trans (sectionAt h)⟩

end Aperture.Names.Mixed.Telescopic
