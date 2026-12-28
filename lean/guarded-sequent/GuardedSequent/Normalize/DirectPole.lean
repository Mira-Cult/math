import GuardedSequent.Normalize.DirectCode

/-! A realizer is tested against every extension of its printing context.
The pole records actual stabilized output of the machine, not mere
existence of an externally found tree. -/
namespace RichGentzen.Direct
open Signed

def Pole (k : Nat) (C : Br) (c : Cmd) :=
  ∃ (m : Nat) (t : Tree), Tree.check k C t = true ∧ ∀ n, m ≤ n → run n C c = some t

variable {k : Nat} {C D G : Br} {a b c : Cmd} {p n v : R}

theorem Pole.halt {t : Tree} (e : step C a = .halt t) (h : Tree.check k C t = true) : Pole k C a := by
  refine ⟨1,t,h,?_⟩
  rintro (_|i) hi
  · omega
  · simp [run,e]

theorem Pole.go (e : step C a = .go b) (h : Pole k C b) : Pole k C a := by
  obtain ⟨m,t,w,r⟩ := h
  refine ⟨m+1,t,w,?_⟩
  rintro (_|i) hi
  · omega
  · simp [run,e,r i (Nat.le_of_succ_le_succ hi)]

theorem Pole.one {f : Tree → Tree} (e : step C a = .one f D b) (h : Pole k D b)
    (s : ∀ t, Tree.check k D t = true → Tree.check k C (f t) = true) : Pole k C a := by
  obtain ⟨m,t,w,r⟩ := h
  refine ⟨m+1,f t,s _ w,?_⟩
  rintro (_|i) hi
  · omega
  · simp [run,e,r i (Nat.le_of_succ_le_succ hi)]

theorem Pole.two {f : Tree → Tree → Tree} (e : step C a = .two f D b G c)
    (h : Pole k D b) (j : Pole k G c)
    (s : ∀ t u, Tree.check k D t = true → Tree.check k G u = true → Tree.check k C (f t u) = true) :
    Pole k C a := by
  obtain ⟨m,t,w,r⟩ := h
  obtain ⟨l,u,z,d⟩ := j
  refine ⟨max m l+1, f t u,s _ _ w z,?_⟩
  rintro (_|i) hi
  · omega
  · simp [run,e,r i (by omega),d i (by omega)]

inductive Value : R → Prop where
  | line (d : Line) : Value (.line d)
  | atom (x y : E) : Value (.atom x y)
  | denied (n : R) : Value (.denied n)
  | pair (p q : R) : Value (.pair p q)
  | family (f : E → R) : Value (.family f)

theorem Value.go (hv : Value v) (h : Pole k C (.send v n)) : Pole k C (.app v n) := by
  cases hv <;> exact Pole.go rfl h

structure F (k : Nat) where
  basis : Br → R → Prop
  values : ∀ {C v}, basis C v → Value v
  mono : ∀ {C D v}, basis C v → C ⊆ D → basis D v

namespace F
variable {X Y : F k}

def N (X : F k) (C : Br) (n : R) :=
  ∀ D, C ⊆ D → ∀ v, X.basis D v → Pole k D (.send v n)

def P (X : F k) (C : Br) (p : R) :=
  ∀ D, C ⊆ D → ∀ n, X.N D n → Pole k D (.app p n)

theorem N.mono (h : X.N C n) (i : C ⊆ D) : X.N D n := fun G t => h G (i.trans t)
theorem P.mono (h : X.P C p) (i : C ⊆ D) : X.P D p := fun G t => h G (i.trans t)

theorem P.run (h : X.P C p) (g : X.N C n) : Pole k C (.app p n) :=
  h _ (List.Subset.refl _) _ g

theorem pos (X : F k) (h : X.basis C v) : X.P C v :=
  fun D i _ g => (X.values h).go (g D (List.Subset.refl _) _ (X.mono h i))

def bot (k : Nat) : F k where
  basis := fun _ _ => False
  values h := False.elim h
  mono h _ := False.elim h

def atom (k : Nat) (x y : E) : F k where
  basis C w := w = .atom x y ∧ Signed.pos (.ap x y) ∈ C
  values := by rintro _ _ ⟨rfl,_⟩; exact .atom x y
  mono h i := ⟨h.1,i h.2⟩

def dual (X : F k) : F k where
  basis C w := ∃ d, w = .denied d ∧ X.N C d
  values := by rintro _ _ ⟨_,rfl,_⟩; exact .denied _
  mono := by rintro _ _ _ ⟨d,rfl,h⟩ i; exact ⟨d,rfl,h.mono i⟩

def conj (X Y : F k) : F k where
  basis C w := ∃ p q, w = .pair p q ∧ X.P C p ∧ Y.P C q
  values := by rintro _ _ ⟨_,_,rfl,_⟩; exact .pair _ _
  mono := by rintro _ _ _ ⟨p,q,rfl,h,g⟩ i; exact ⟨p,q,rfl,h.mono i,g.mono i⟩

variable {α : Type} {tag : α → E} {A : α → F k}
def all (tag : α → E) (A : α → F k) : F k where
  basis C w := ∃ f, w = .family f ∧ ∀ u, (A u).P C (f (tag u))
  values := by rintro _ _ ⟨_,rfl,_⟩; exact .family _
  mono := by rintro _ _ _ ⟨f,rfl,h⟩ i; exact ⟨f,rfl,fun u => (h u).mono i⟩

theorem N.flip (h : X.dual.N C n) : X.P C (.flip n) := by
  intro D i d g
  exact Pole.go rfl (X.dual.pos ⟨d,rfl,g⟩ |>.run (h.mono i))

theorem P.unflip (h : X.dual.P C p) : X.N C (.unflip p) := by
  intro D i w g
  refine Pole.go (b:=.app p (.oppose w)) rfl (h D i _ ?_)
  rintro G j _ ⟨d,rfl,z⟩
  exact Pole.go rfl ((X.pos (X.mono g j)).run z)

theorem P.left (h : (X.conj Y).P C p) : X.P C (.proj true p) := by
  intro D i d g
  refine Pole.go (b:=.app p (.select true d)) rfl (h D i _ ?_)
  rintro G j _ ⟨w,u,rfl,z,_⟩
  exact Pole.go rfl (z.run (g.mono j))

theorem P.right (h : (X.conj Y).P C p) : Y.P C (.proj false p) := by
  intro D i d g
  refine Pole.go (b:=.app p (.select false d)) rfl (h D i _ ?_)
  rintro G j _ ⟨w,u,rfl,_,z⟩
  exact Pole.go rfl (z.run (g.mono j))

theorem P.inst (h : (all tag A).P C p) (u : α) : (A u).P C (.inst (tag u) p) := by
  intro D i d g
  refine Pole.go (b:=.app p (.ask (tag u) d)) rfl (h D i _ ?_)
  rintro G j _ ⟨f,rfl,z⟩
  exact Pole.go rfl ((z u).run (g.mono j))
end F
end RichGentzen.Direct
