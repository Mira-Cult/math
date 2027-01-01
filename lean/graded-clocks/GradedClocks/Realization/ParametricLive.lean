import GradedClocks.Realization.ParametricRealize

/-! Age-indexed views of finite-grade roles. Relations commute with
every common extension, including a restricted lift over a positive pin.
A fresh pivot and two actual maps implement a positive application. -/
namespace Aperture.Graded.ParametricLive
open Aperture.Graded.Raw
open Aperture.Graded.ParametricRealize (Runtime Demand At Arr All Closed Wraps Maps Cast Saved)
open Aperture.Tier (Ty Obj)
open Aperture.Tier.Factor (Cut)

variable {ι : Type} {g d j k c i a h t : Nat} {b : Runtime ι g d} {m n l : Link}
  {A B C D : Demand ι g}

def Key (m : Link) (c i j : Nat) :=
  m.get false c i = some j ∧ m.get true c j = some i

theorem Key.succ (e : Key m c i j) {p : Option Nat} :
    Key (.lift p m) c (i+1) (j+1) := by simp [Key,Link.get,e.1,e.2]

theorem here (m : Link) (c : Nat) : Key (.lift none m) c 0 0 := by
  simp [Key,Link.get]

def Ext (m n : Link) (x y : Nat) :=
  ∀ {c i j}, Key m c i j → Key n c (i+x) (j+y)

variable {x y u v : Nat}
theorem Ext.refl (m : Link) : Ext m m 0 0 := fun e => e

theorem Ext.trans (e : Ext m n x y) (f : Ext n l u v) :
    Ext m l (x+u) (y+v) := by
  intro c i j k
  simpa [Nat.add_assoc] using f (e k)

theorem Ext.next (e : Ext m n x y) {p} : Ext m (.lift p n) (x+1) (y+1) :=
  fun k => (e k).succ

theorem extShift (z : Nat) : Ext (.shift 0) (.shift z) 0 z := by
  intro c i j h
  simp [Key, Link.get] at h ⊢
  omega

theorem extSame (z : Nat) : Ext (.shift 0) (.shift 0) z z := by
  intro c i j h
  simp [Key, Link.get] at h ⊢
  omega

theorem extHide (z : Nat) : Ext (.shift 0) (gap z) z (z+1) := by
  induction z with
  | zero => exact extShift 1
  | succ z ih => exact Ext.next ih

structure Ready (A : Demand ι g) (i : Nat) : Prop where
  closed : Closed A
  wrap : Wraps i A

theorem Ready.grow (p : Ready A i) (e : i ≤ j) : Ready A j :=
  ⟨p.closed, fun h f => p.wrap (Nat.le_trans e h) f⟩

theorem Ready.arr (p : Ready A i) (q : Ready B j) : Ready (Arr b A B) (max i j+1) :=
  ⟨ParametricRealize.arrClosed (b:=b) (A:=A) (B:=B) q.closed, ParametricRealize.arrWrap p.wrap q.wrap⟩

theorem readyAll {α : Type} {F : α → Demand ι g} (p : ∀ Y, Ready (F Y) i) :
    Ready (All b F) (i+1) :=
  ⟨ParametricRealize.allClosed (b:=b) (F:=F) fun Y => (p Y).closed, ParametricRealize.allWrap fun Y => (p Y).wrap⟩

theorem readyAtom (e : Closed A) (c n : Nat) : Ready (At c n A) 0 :=
  ⟨ParametricRealize.atClosed (A:=A) (c:=c) (i:=n) e, ParametricRealize.atomWrap⟩

def Duo (m : Link) (i : Nat) (A B : Demand ι g) :=
  ∀ ⦃s⦄, i ≤ s → Maps m false s A B ∧ Maps m true s B A

theorem Duo.grow (p : Duo m i A B) (e : i ≤ j) : Duo m j A B :=
  by intro s h; exact p (Nat.le_trans e h)

theorem Duo.arr (p : Duo m i A B) (q : Duo m j C D) :
    Duo m (max i j+1) (Arr b A C) (Arr b B D) := by
  intro s e
  cases s with
  | zero => omega
  | succ s =>
    have g := p (s:=s) (by omega)
    have f := q (s:=s) (by omega)
    exact ⟨ParametricRealize.arrMap g.2 f.1,ParametricRealize.arrMap g.1 f.2⟩

theorem duoAll {α : Type} {F H : α → Demand ι g}
    (p : ∀ Y, Duo (.lift none m) i (F Y) (H Y)) :
    Duo m (i+1) (All b F) (All b H) := by
  intro s e
  cases s with
  | zero => omega
  | succ s =>
    have g := fun Y => p Y (s:=s) (by omega)
    exact ⟨ParametricRealize.allMap fun Y => (g Y).1,ParametricRealize.allMap fun Y => (g Y).2⟩

theorem duoAtom (e : Key m c i j) (p : c ≠ 0 → Key m (c-1) 0 0) :
    Duo m 0 (At c i A) (At c j A) :=
  by intro _ _; exact ⟨ParametricRealize.atomMap e.1 (fun g => (p g).1), ParametricRealize.atomMap e.2 (fun g => (p g).2)⟩

abbrev ObjAt (ι : Type) (g : Nat) := Obj (ParametricRealize.Slot ι g)

def Input (ι : Type) (g : Nat) : Nat → Type
  | 0 => Unit
  | k+1 => ObjAt ι g k

abbrev View (ι : Type) (g k : Nat) := Nat → Input ι g k → Demand ι g

def liftAt (m : Link) (p : Bool) : Nat → Link
  | 0 => m
  | k+1 => .lift (if p then some k else none) m

def atRole : (k : Nat) → Nat → ObjAt ι g k → View ι g k
  | 0, i, X => fun z _ => At 0 (i+z) X.pred
  | k+1, i, F => fun z Y => At (k+1) (i+z+1) (F Y).pred

def now (A : View ι g 0) := A 0 ()

def later (A : View ι g k) (n : Nat) : View ι g k := fun z x => A (n+z) x

theorem laterAdd (A : View ι g k) (m n : Nat) :
    later (later A m) n = later A (m+n) := by
  funext z Y; simp [later,Nat.add_assoc]

@[simp] theorem later0 (A : View ι g k) : later A 0 = A := by
  funext z Y; simp [later]

def Holds (A : View ι g k) (i : Nat) := ∀ z Y, Ready (A z Y) i

def Rel (m : Link) (i : Nat) (A B : View ι g k) :=
  ∀ ⦃n x y⦄, Ext m n x y → ∀ (p : Bool) (Y : Input ι g k),
    Duo (liftAt n p k) i (A x Y) (B y Y)

structure Natural (A : View ι g k) (i : Nat) : Prop where
  good : Holds A i
  related : Rel (.shift 0) i A A

variable {S T U : View ι g k}

theorem Rel.ext (p : Rel m i S T) (e : Ext m n x y) :
    Rel n i (later S x) (later T y) :=
  by intro _ _ _ h r Y; exact p (e.trans h) r Y

theorem Rel.pair (p : Rel m i S T) (Y : Input ι g k) (r : Bool := false) :
    Duo (liftAt m r k) i (S 0 Y) (T 0 Y) :=
  p (Ext.refl _) r Y

theorem Rel.grow (p : Rel m i S T) (e : i ≤ j) : Rel m j S T :=
  by intro _ _ _ k x y; exact Duo.grow (p k x y) e

theorem Natural.grow (p : Natural S i) (e : i ≤ j) : Natural S j :=
  ⟨fun x y => (p.good x y).grow e, Rel.grow p.related e⟩

theorem Natural.later (p : Natural S i) (x : Nat) : Natural (ParametricLive.later S x) i :=
  ⟨fun _ _ => p.good _ _, Rel.ext p.related (extSame x)⟩

theorem Natural.step (p : Natural S i) (x : Nat) : Rel (.shift x) i S (ParametricLive.later S x) := by
  simpa only [later0] using Rel.ext p.related (extShift x)

theorem atRel (e : Key m k i j) (X : ObjAt ι g k) :
    Rel m 0 (atRole k i X) (atRole k j X) := by
  intro n x y h p Y
  cases k with
  | zero => exact duoAtom (h e) (by simp)
  | succ k =>
    apply duoAtom (h e).succ
    intro _
    cases p <;> simp [Key,Link.get]

theorem atNatural (k i : Nat) (X : ObjAt ι g k) : Natural (atRole k i X) 0 := by
  refine ⟨?_, atRel (by simp [Key,Link.get]) X⟩
  intro z Y
  cases k with
  | zero => exact readyAtom (A:=X.pred) X.closed _ _
  | succ k => exact readyAtom (A:=(X Y).pred) (X Y).closed _ _

structure Store (ι : Type) (g : Nat) where
  root : Nat
  atV : (j : Nat) → Nat → View ι g j

variable {G H L : Store ι g} {R : Nat}

def rise (G : Store ι g) (z : Nat) : Store ι g :=
  ⟨G.root+z, fun k i => later (G.atV k i) z⟩

def bind (G : Store ι g) (k : Nat) (S : View ι g k) : Store ι g :=
  ⟨G.root, fun j => if e : k = j then fun
    | 0 => e ▸ S
    | i+1 => G.atV j i
    else G.atV j⟩

def plus (G : Store ι g) (k : Nat) (X : ObjAt ι g k) : Store ι g :=
  bind (rise G 1) k (atRole k 0 X)

@[simp] theorem rise0 (G : Store ι g) : rise G 0 = G := by
  cases G; simp [rise]

theorem riseAdd (G : Store ι g) (x y : Nat) : rise (rise G x) y = rise G (x+y) := by
  simp [rise,laterAdd,Nat.add_assoc]

@[simp] theorem bind0 (G : Store ι g) (k : Nat) (A : View ι g k) :
    (bind G k A).atV k 0 = A := by simp [bind]

@[simp] theorem bindS (G : Store ι g) (k : Nat) (A : View ι g k) (i : Nat) :
    (bind G k A).atV k (i+1) = G.atV k i := by simp [bind]

theorem bindN (G : Store ι g) (A : View ι g k) (e : k ≠ j) :
    (bind G k A).atV j = G.atV j := by simp [bind,e]

structure Valid (R : Nat) (G : Store ι g) : Prop where
  atV : ∀ k i, Natural (G.atV k i) R

structure Via (m : Link) (R : Nat) (G H : Store ι g) : Prop where
  root : Key m 0 G.root H.root
  atV : ∀ k i, Rel m R (G.atV k i) (H.atV k i)

theorem Valid.grow (h : Valid R G) (e : R ≤ i) : Valid i G :=
  ⟨fun k n => (h.atV k n).grow e⟩

theorem Valid.self (h : Valid R G) : Via (.shift 0) R G G :=
  ⟨by simp [Key,Link.get], fun k i => (h.atV k i).related⟩

theorem Valid.rise (h : Valid R G) (x : Nat) : Valid R (ParametricLive.rise G x) :=
  ⟨fun k i => (h.atV k i).later x⟩

theorem Valid.bind (h : Valid R G) (t : Natural S R) : Valid R (ParametricLive.bind G k S) := by
  constructor
  intro j i
  by_cases e : k = j
  · subst j; cases i with
    | zero => rw [bind0]; exact t
    | succ i => rw [bindS]; exact h.atV _ _
  · rw [bindN G S e]; exact h.atV _ _

theorem Valid.plus (h : Valid R G) (k : Nat) (X : ObjAt ι g k) :
    Valid R (ParametricLive.plus G k X) :=
  (h.rise 1).bind ((atNatural _ _ X).grow (Nat.zero_le _))

theorem Via.ext (h : Via m R G H) (e : Ext m n x y) :
    Via n R (rise G x) (rise H y) :=
  ⟨e h.root,fun k i => Rel.ext (h.atV k i) e⟩

theorem Via.bind (h : Via m R G H) (r : Rel m R S T) :
    Via m R (ParametricLive.bind G k S) (ParametricLive.bind H k T) := by
  refine ⟨h.root,?_⟩
  intro j i
  by_cases e : k = j
  · subst j; cases i with
    | zero => rw [bind0,bind0]; exact r
    | succ i => rw [bindS,bindS]; exact h.atV _ _
  · rw [bindN G S e,bindN H T e]; exact h.atV _ _

theorem Via.next (h : Via m R G H) {p : Option Nat} :
    Via (.lift p m) R (rise G 1) (rise H 1) := h.ext (Ext.next (Ext.refl _))

theorem Via.plus (h : Via m R G H) (k : Nat) (X : ObjAt ι g k)
    (p : Bool := false) :
    Via (liftAt m p (k+1)) R (ParametricLive.plus G k X) (ParametricLive.plus H k X) := by
  apply h.next.bind
  exact Rel.grow (atRel (by cases p <;> simp [Key,Link.get]) X) (Nat.zero_le _)

theorem Valid.shift (h : Valid R G) (x : Nat) : Via (.shift x) R G (ParametricLive.rise G x) := by
  simpa only [rise0] using h.self.ext (extShift x)

def mapD (b : Runtime ι g d) : (k : Nat) → View ι g k → View ι g k → Demand ι g
  | 0, S, T => Arr b (S 0 ()) (T 0 ())
  | k+1, S, T => All b fun Y : ObjAt ι g k => Arr b (S 0 Y) (T 0 Y)

theorem mapReady (p : Holds S i) (q : Holds T j) :
    Ready (mapD b k S T) (max i j+2) := by
  cases k with
  | zero => exact ((p 0 ()).arr (q 0 ())).grow (Nat.le_succ _)
  | succ k => exact readyAll fun Y => (p 0 Y).arr (q 0 Y)

theorem mapDuo {P Q : View ι g k} (p : Rel m i S P) (q : Rel m j T Q) :
    Duo m (max i j+2) (mapD b k S T) (mapD b k P Q) := by
  cases k with
  | zero => exact Duo.grow (Duo.arr (p.pair ()) (q.pair ())) (Nat.le_succ _)
  | succ k => exact duoAll fun Y => Duo.arr (p.pair Y) (q.pair Y)

def pivot (k : Nat) (Y : ObjAt ι g k) := atRole k 0 Y

def shell (b : Runtime ι g d) (k : Nat) (U : View ι g k) (Y : ObjAt ι g k) (A : Demand ι g) :=
  Arr b (mapD b k U (pivot k Y)) (Arr b (mapD b k (pivot k Y) U) A)

def shield (b : Runtime ι g d) (k : Nat) (F : View ι g (k+1)) (U : View ι g k) :=
  All b fun Y : ObjAt ι g k => shell b k (later U 1) Y (F 0 Y)

theorem shellReady (p : Holds S i) (q : Ready A i) (Y : ObjAt ι g k) :
    Ready (shell b k S Y A) (i+4) := by
  have x := (atNatural k 0 Y).good
  exact ((mapReady p x).arr ((mapReady x p).arr q)).grow (by omega)

theorem shellDuo (p : Rel (.lift none m) i S T) (q : Duo (.lift none m) i A B)
    (Y : ObjAt ι g k) :
    Duo (.lift none m) (i+4) (shell b k S Y A) (shell b k T Y B) := by
  have x := atRel (here m k) Y
  exact Duo.grow (Duo.arr (mapDuo p x) (Duo.arr (mapDuo x p) q)) (by omega)

theorem shieldReady {F : View ι g (k+1)} (p : Holds S i) (q : Holds F i) :
    Ready (shield b k F S) (i+5) :=
  readyAll fun Y => shellReady (S := later S 1) (fun z X => p (1+z) X) (q 0 Y) Y

theorem shieldDuo {F H : View ι g (k+1)} (p : Rel m i S T) (q : Rel m i F H) :
    Duo m (i+5) (shield b k F S) (shield b k H T) :=
  duoAll fun Y => shellDuo (Rel.ext p (Ext.next (Ext.refl m))) (q.pair Y) Y

end Aperture.Graded.ParametricLive
