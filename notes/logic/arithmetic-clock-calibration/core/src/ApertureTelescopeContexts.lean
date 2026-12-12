import ApertureTelescopeStages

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

theorem numerals : SortTy.nat.level < vmax+4 := by change 0 < vmax+4; omega
theorem fitEnv (j : Hue vmax) : (sig vmax j).level+1 < vmax+4 := admissible (by omega) j

def Read (M : Henkin (vmax+4)) (G : Store vmax) (i : NumTm) (A : Store vmax) :=
  ∀ j, Row M (sig vmax j) (G j) i (A j)

def Cons (M : Henkin (vmax+4)) (G A H : Store vmax) :=
  ∀ j, Push M (sig vmax j) (G j) (A j) (H j)

theorem reading (M : Henkin (vmax+4)) (G : Store vmax) (i : NumTm) : ∃ A, Read M G i A :=
  bundle (R := fun j A => Row M (sig vmax j) (G j) i A)
    (fun j => read M (fitEnv j) (G j) i)

theorem Read.unique {G A B : Store vmax} {i : NumTm} (u : Read M G i A) (v : Read M G i B) :
    ∀ j, Same M (.set (sig vmax j)) (A j) (B j) :=
  fun j => Row.unique (fitEnv j) (u j) (v j)

theorem fillAll (M : Henkin (vmax+4)) (g : 2 ≤ vmax+4) (A : Store vmax) : ∃ G, ∀ i, Read M G i A := by
  obtain ⟨G,h⟩ := bundle (R := fun j G => ∀ i, Row M (sig vmax j) G i (A j))
    (fun j => constant M g (fitEnv j) (A j))
  exact ⟨G,fun i j => h j i⟩

theorem extend (M : Henkin (vmax+4)) (g : 2 ≤ vmax+4) (G A : Store vmax) : ∃ H, Cons M G A H :=
  bundle (R := fun j H => Push M (sig vmax j) (G j) (A j) H)
    (fun j => push M g (fitEnv j) (G j) (A j))

theorem Cons.here {G A H : Store vmax} (h : Cons M G A H) : Read M H .zero A :=
  fun j => (h j).1

theorem Cons.there {G A H : Store vmax} (h : Cons M G A H) (i : NumTm) (B : Store vmax) :
    Read M H i.succ B ↔ Read M G i B :=
  forall_congr' fun j => (h j).2 i (B j)

theorem Form.readEnv (M : Henkin (vmax+4)) {G A : Y → Store vmax} {i : Y → NumTm}
    (u : Fields a (sig vmax) G) (v : Atom a .nat i) (w : Fields a (sig vmax) A) :
    Form M a (fun y => Read M (G y) (i y) (A y)) :=
  Form.finite (F := fun j y => Row M (sig vmax j) (G y j) (i y) (A y j))
    (fun j => Form.row M (fitEnv j) (u j) v (w j))

theorem Form.extendEnv (M : Henkin (vmax+4)) {G A H : Y → Store vmax}
    (u : Fields a (sig vmax) G) (v : Fields a (sig vmax) A)
    (w : Fields a (sig vmax) H) : Form M a (fun y => Cons M (G y) (A y) (H y)) :=
  Form.finite (F := fun j y => Push M (sig vmax j) (G y j) (A y j) (H y j))
    (fun j => Form.push M (fitEnv j) (u j) (v j) (w j))

theorem Form.forEnvs {F : Store vmax → Y → Prop}
    (p : ∀ {Z : Type} {b : Z → Assign.Map} {j : Z → Y},
      Lift a b j → ∀ f, Fields b (sig vmax) f → Form M b (fun z => F (f z) (j z))) :
    Form M a (fun y => ∀ v, F v y) :=
  Form.allVec _ fitEnv p


theorem Form.someEnvs {F : Store vmax → Y → Prop}
    (p : ∀ {Z : Type} {b : Z → Assign.Map} {j : Z → Y},
      Lift a b j → ∀ f, Fields b (sig vmax) f → Form M b (fun z => F (f z) (j z))) :
    Form M a (fun y => ∃ v, F v y) := by
  have h := Form.forEnvs (M := M) (a := a) (F := fun w y => ¬ F w y)
    (fun l f u => (p l f u).neg)
  exact h.neg.iffOf fun _ => Classical.not_forall_not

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
