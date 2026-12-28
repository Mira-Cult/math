import GuardedSequent.Core.Graft
/-! Biorthogonal interpretation on signed contexts. The pole is the
cofinite calculus; at the end Proves.finite exports literal finite trees. -/
namespace RichGentzen
open Signed
variable {k : Nat} {C D R : Br} {x y a b : E} {s m : Signed}

theorem sub_cons (s : Signed) (C : Br) : C ⊆ s :: C :=
  List.subset_cons_of_subset _ (List.Subset.refl _)

def Polar (k : Nat) (X : Br → Prop) (C : Br) : Prop := ∀ D, C ⊆ D → X D → Cof k D

structure Fact (k : Nat) where
  sat : Br → Prop
  mono : ∀ {C D}, sat C → C ⊆ D → sat D
  build : ∀ {C}, Polar k (Polar k sat) C → sat C

instance : CoeFun (Fact k) (fun _ => Br → Prop) := ⟨Fact.sat⟩

theorem Polar.mono {X} (p : Polar k X C) (u : C ⊆ D) : Polar k X D :=
  fun R v => p R (u.trans v)

namespace Fact
variable {X Y : Fact k}
def dual (X : Fact k) : Fact k where
  sat := Polar k X.sat
  mono := Polar.mono
  build := by
    intro C p D h x
    apply p D h
    intro R s q
    exact q R (List.Subset.refl _) (X.mono x s)

def conj (X Y : Fact k) : Fact k where
  sat := fun C => X C ∧ Y C
  mono := fun p h => ⟨X.mono p.1 h, Y.mono p.2 h⟩
  build := fun p =>
    ⟨X.build (fun D g u => p D g (fun R h a => u R h a.1)),
     Y.build (fun D g u => p D g (fun R h a => u R h a.2))⟩

def all {α : Type} (X : α → Fact k) : Fact k where
  sat := fun C => ∀ u, X u C
  mono := fun p h u => (X u).mono (p u) h
  build := fun p u => (X u).build (fun D g z => p D g (fun R h a => z R h (a u)))

def bot (k : Nat) : Fact k where
  sat := Cof k
  mono := Proves.mono
  build := fun p => p _ (List.Subset.refl _) (fun _ _ q => q)

def atom (k : Nat) (a : E) : Fact k where
  sat := fun C => Cof k (neg a :: C)
  mono := fun p h => p.mono (List.cons_subset_cons _ h)
  build := by
    intro C p
    apply p _ (sub_cons _ _)
    intro R g u
    apply u.mono
    intro z h
    rcases List.mem_cons.mp h with rfl|hz
    · exact g (by simp)
    · exact hz

def arr (X Y : Fact k) := (X.conj Y.dual).dual
def iff (X Y : Fact k) := (X.arr Y).conj (Y.arr X)
def disj (X Y : Fact k) := (X.dual.conj Y.dual).dual
def ex {α : Type} (X : α → Fact k) := (all (fun v => (X v).dual)).dual

theorem app (p : X C) (q : X.dual C) : Cof k C := q C (List.Subset.refl _) p
theorem introArr (p : ∀ D, C ⊆ D → X D → Y D) : (X.arr Y) C :=
  fun D d q => app (p D d q.1) q.2
theorem applyArr (p : (X.arr Y) C) (q : X C) : Y C :=
  Y.build (fun D h r => p D h ⟨X.mono q h, r⟩)
theorem applyArrAt (p : (X.arr Y) C) (h : C ⊆ D) (q : X D) : Y D :=
  applyArr ((X.arr Y).mono p h) q
theorem introEx {α : Type} {P : α → Fact k} (v : α) (p : P v C) : ex P C :=
  fun _D h u => app ((P v).mono p h) (u v)

theorem lift (X : Fact k) (h : ∀ D, C ⊆ D → Cof k (s::D) → Cof k D)
    (p : X (s::C)) : X C := by
  apply X.build
  intro D u n
  exact h D u (app (X.mono p (List.cons_subset_cons _ u)) (n.mono (sub_cons _ D)))

theorem ofClosed (X : Fact k) (p : Cof k C) : X C :=
  X.build (fun _ h _ => p.mono h)
end Fact

structure Bracket (a : E) (X : Fact k) : Prop where
  positive : ∀ {C : Br}, pos a ∈ C → X C
  negative : ∀ {C : Br}, neg a ∈ C → X.dual C

namespace Bracket
variable {X Y : Fact k}

theorem bot (k : Nat) : Bracket .bot (Fact.bot k) :=
  ⟨fun p => .bot p, fun _ _ _ q => q⟩

theorem eq (k : Nat) (x y : E) : Bracket (.eq x y) (Fact.atom k (.eq x y)) := by
  constructor
  · intro C h
    exact .clashE (x := x) (y := y) (.hyp (by simp [h])) (by simp)
  · intro C h R u q
    apply q.mono
    intro s m
    rcases List.mem_cons.mp m with rfl|g
    · exact u h
    · exact g

theorem ap (k : Nat) (x y : E) : Bracket (.ap x y) (Fact.atom k (.ap x y)) := by
  constructor
  · intro C h
    exact .clash (x := x) (y := y) (by simp [h]) (by simp)
  · intro C h R u q
    apply q.mono
    intro s m
    rcases List.mem_cons.mp m with rfl|g
    · exact u h
    · exact g

theorem not (p : Bracket a X) : Bracket (.neg a) X.dual := by
  constructor
  · intro C h
    exact X.dual.lift (s := neg a) (fun _ u => .notT (u h)) (p.negative (by simp))
  · intro C h
    have x : X C := X.lift (s := pos a) (fun _ u => .notF (u h)) (p.positive (by simp))
    exact fun D u n => Fact.app (X.mono x u) n

theorem and (p : Bracket a X) (q : Bracket b Y) : Bracket (.conj a b) (X.conj Y) := by
  constructor
  · intro C h
    apply (X.conj Y).build
    intro D u r
    have i : D ⊆ pos a :: pos b :: D := (sub_cons _ _).trans (sub_cons _ _)
    exact .andT (u h) (Fact.app (X := X.conj Y)
      ⟨p.positive (by simp), q.positive (by simp)⟩ (r.mono i))
  · intro C h D u r
    exact .andF (u h) (Fact.app (X.mono r.1 (sub_cons (neg a) D)) (p.negative (by simp)))
      (Fact.app (Y.mono r.2 (sub_cons (neg b) D)) (q.negative (by simp)))

theorem arr (p : Bracket a X) (q : Bracket b Y) : Bracket (.arr a b) (X.arr Y) :=
  (p.and q.not).not
theorem iff (p : Bracket a X) (q : Bracket b Y) : Bracket (.iff a b) (X.iff Y) :=
  (p.arr q).and (q.arr p)
theorem disj (p : Bracket a X) (q : Bracket b Y) : Bracket (.disj a b) (X.disj Y) :=
  (p.not.and q.not).not

theorem beta {s : Nat} {t : E} (p : Bracket (E.plug t 0 a) X) :
    Bracket (.ap (.abs s a) t) X := by
  constructor
  · intro C h
    exact X.lift (s := pos (E.plug t 0 a)) (fun _ u => .betaT (u h)) (p.positive (by simp))
  · intro C h
    exact X.dual.lift (s := neg (E.plug t 0 a)) (fun _ u => .betaF (u h)) (p.negative (by simp))

theorem all {α : Type} {s : Nat} {P : α → Fact k}
    (tag : α → E) (good : ∀ v, OK k [] (tag v) (.obj s))
    (param : ∀ n, ∃ v, tag v = .p s n)
    (p : ∀ v, Bracket (E.plug (tag v) 0 a) (P v)) :
    Bracket (.all s a) (Fact.all P) := by
  constructor
  · intro C h v
    exact (P v).lift (s := pos (E.plug (tag v) 0 a))
      (fun _ u => .allT (u h) (good v)) ((p v).positive (by simp))
  · intro C h D u w
    apply Proves.cof (u h) (Nat.le_refl _)
    intro n _
    obtain ⟨v,e⟩ := param n
    rw [← e]
    exact Fact.app ((P v).mono (w v) (sub_cons (neg (E.plug (tag v) 0 a)) D))
      ((p v).negative (by simp))

theorem ex {α : Type} {s : Nat} {P : α → Fact k}
    (tag : α → E) (good : ∀ v, OK k [] (tag v) (.obj s))
    (param : ∀ n, ∃ v, tag v = .p s n)
    (p : ∀ v, Bracket (E.plug (tag v) 0 a) (P v)) :
    Bracket (.ex s a) (Fact.ex P) :=
  (all (a := E.neg a) (P := fun v => (P v).dual) tag good param (fun v => (p v).not)).not

theorem identity (p : Bracket a X) : CF k [pos a, neg a] :=
  (Fact.app (C := [pos a,neg a]) (p.positive (by simp)) (p.negative (by simp))).finite
end Bracket
end RichGentzen
