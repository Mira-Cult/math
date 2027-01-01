import GradedClocks.Internal.ApertureTierRealize
import GradedClocks.Realization.ParametricLive

/-! Age-indexed views of finite-grade roles. Relations commute with
every common extension, including a restricted lift over a positive pin.
A fresh pivot and two actual maps implement a positive application. -/
namespace Aperture.Graded.Live
open Aperture.Graded.Raw
open Aperture.Graded.Realize (Demand At Arr All Closed Wraps Maps Cast Saved)
open Aperture.Tier (Ty Obj)
open Aperture.Tier.Factor (Cut)

variable {g d j k c i a h t : Nat} {b : Body g d} {m n l : Link}
  {A B C D : Demand g d}

def Key (m : Link) (c i j : Nat) :=
  m.get false c i = some j ∧ m.get true c j = some i

theorem Key.succ (e : Key m c i j) {p : Option Nat} :
    Key (.lift p m) c (i+1) (j+1) := by
  first | (apply ParametricLive.Key.succ (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Key.succ <;> assumption)

theorem here (m : Link) (c : Nat) : Key (.lift none m) c 0 0 := by
  first | (apply ParametricLive.here (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.here <;> assumption)

def Ext (m n : Link) (x y : Nat) :=
  ∀ {c i j}, Key m c i j → Key n c (i+x) (j+y)

variable {x y u v : Nat}
theorem Ext.refl (m : Link) : Ext m m 0 0 := by
  first | (apply ParametricLive.Ext.refl (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Ext.refl <;> assumption)

theorem Ext.trans (e : Ext m n x y) (f : Ext n l u v) :
    Ext m l (x+u) (y+v) := by
  first | (apply ParametricLive.Ext.trans (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Ext.trans <;> assumption)

theorem Ext.next (e : Ext m n x y) {p} : Ext m (.lift p n) (x+1) (y+1) := by
  first | (apply ParametricLive.Ext.next (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Ext.next <;> assumption)

theorem extShift (z : Nat) : Ext (.shift 0) (.shift z) 0 z := by
  first | (apply ParametricLive.extShift (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.extShift <;> assumption)

theorem extSame (z : Nat) : Ext (.shift 0) (.shift 0) z z := by
  first | (apply ParametricLive.extSame (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.extSame <;> assumption)

theorem extHide (z : Nat) : Ext (.shift 0) (gap z) z (z+1) := by
  first | (apply ParametricLive.extHide (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.extHide <;> assumption)

abbrev Ready (A : Demand g d) (i : Nat) : Prop := ParametricLive.Ready A i

namespace Ready
abbrev mk {g d : Nat} := @ParametricLive.Ready.mk (Body g d) g
abbrev closed {g d : Nat} {A : Demand g d} {i : Nat} (s : Ready A i) := @ParametricLive.Ready.closed (Body g d) g A i s
abbrev wrap {g d : Nat} {A : Demand g d} {i : Nat} (s : Ready A i) := @ParametricLive.Ready.wrap (Body g d) g A i s
noncomputable abbrev rec {g d : Nat} := @ParametricLive.Ready.rec (Body g d) g
noncomputable abbrev recOn {g d : Nat} := @ParametricLive.Ready.recOn (Body g d) g
noncomputable abbrev casesOn {g d : Nat} := @ParametricLive.Ready.casesOn (Body g d) g
end Ready

theorem Ready.grow (p : Ready A i) (e : i ≤ j) : Ready A j := by
  first | (apply ParametricLive.Ready.grow (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Ready.grow <;> assumption)

theorem Ready.arr (p : Ready A i) (q : Ready B j) : Ready (Arr b A B) (max i j+1) := by
  first | (apply ParametricLive.Ready.arr (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Ready.arr <;> assumption)

theorem readyAll {α : Type} {F : α → Demand g d} (p : ∀ Y, Ready (F Y) i) :
    Ready (All b F) (i+1) := by
  first | (apply ParametricLive.readyAll (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.readyAll <;> assumption)

theorem readyAtom (e : Closed A) (c n : Nat) : Ready (At c n A) 0 := by
  first | (apply ParametricLive.readyAtom (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.readyAtom <;> assumption)

def Duo (m : Link) (i : Nat) (A B : Demand g d) :=
  ∀ ⦃s⦄, i ≤ s → Maps m false s A B ∧ Maps m true s B A

theorem Duo.grow (p : Duo m i A B) (e : i ≤ j) : Duo m j A B := by
  first | (apply ParametricLive.Duo.grow (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Duo.grow <;> assumption)

theorem Duo.arr (p : Duo m i A B) (q : Duo m j C D) :
    Duo m (max i j+1) (Arr b A C) (Arr b B D) := by
  first | (apply ParametricLive.Duo.arr (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Duo.arr <;> assumption)

theorem duoAll {α : Type} {F H : α → Demand g d}
    (p : ∀ Y, Duo (.lift none m) i (F Y) (H Y)) :
    Duo m (i+1) (All b F) (All b H) := by
  first | (apply ParametricLive.duoAll (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.duoAll <;> assumption)

theorem duoAtom (e : Key m c i j) (p : c ≠ 0 → Key m (c-1) 0 0) :
    Duo m 0 (At c i A) (At c j A) := by
  first | (apply ParametricLive.duoAtom (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.duoAtom <;> assumption)

abbrev ObjAt (g d : Nat) := Obj (Realize.Slot g d)

abbrev Input (g d : Nat) : Nat → Type := ParametricLive.Input (Body g d) g

abbrev View (g d k : Nat) := ParametricLive.View (Body g d) g k

def liftAt (m : Link) (p : Bool) : Nat → Link
  | 0 => m
  | k+1 => .lift (if p then some k else none) m

def atRole : (k : Nat) → Nat → ObjAt g d k → View g d k := ParametricLive.atRole

def now (A : View g d 0) : Demand g d := A 0 ()

def later (A : View g d k) (n : Nat) : View g d k := fun z x => A (n+z) x

theorem laterAdd (A : View g d k) (m n : Nat) :
    later (later A m) n = later A (m+n) := by
  first | (apply ParametricLive.laterAdd (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.laterAdd <;> assumption)

@[simp] theorem later0 (A : View g d k) : later A 0 = A := by
  first | (apply ParametricLive.later0 (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.later0 <;> assumption)

def Holds (A : View g d k) (i : Nat) := ∀ z Y, Ready (A z Y) i

def Rel (m : Link) (i : Nat) (A B : View g d k) :=
  ∀ ⦃n x y⦄, Ext m n x y → ∀ (p : Bool) (Y : Input g d k),
    Duo (liftAt n p k) i (A x Y) (B y Y)

abbrev Natural (A : View g d k) (i : Nat) : Prop := ParametricLive.Natural A i

namespace Natural
abbrev mk {g d : Nat} := @ParametricLive.Natural.mk (Body g d) g
abbrev good {g d : Nat} {k i : Nat} {A : View g d k} (s : Natural A i) := @ParametricLive.Natural.good (Body g d) g k A i s
abbrev related {g d : Nat} {k i : Nat} {A : View g d k} (s : Natural A i) := @ParametricLive.Natural.related (Body g d) g k A i s
noncomputable abbrev rec {g d : Nat} := @ParametricLive.Natural.rec (Body g d) g
noncomputable abbrev recOn {g d : Nat} := @ParametricLive.Natural.recOn (Body g d) g
noncomputable abbrev casesOn {g d : Nat} := @ParametricLive.Natural.casesOn (Body g d) g
end Natural

variable {S T U : View g d k}

theorem Rel.ext (p : Rel m i S T) (e : Ext m n x y) :
    Rel n i (later S x) (later T y) := by
  first | (apply ParametricLive.Rel.ext (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Rel.ext <;> assumption)

theorem Rel.pair (p : Rel m i S T) (Y : Input g d k) (r : Bool := false) :
    Duo (liftAt m r k) i (S 0 Y) (T 0 Y) := by
  first | (apply ParametricLive.Rel.pair (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Rel.pair <;> assumption)

theorem Rel.grow (p : Rel m i S T) (e : i ≤ j) : Rel m j S T := by
  first | (apply ParametricLive.Rel.grow (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Rel.grow <;> assumption)

theorem Natural.grow (p : Natural S i) (e : i ≤ j) : Natural S j := by
  first | (apply ParametricLive.Natural.grow (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Natural.grow <;> assumption)

theorem Natural.later (p : Natural S i) (x : Nat) : Natural (Live.later S x) i := by
  first | (apply ParametricLive.Natural.later (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Natural.later <;> assumption)

theorem Natural.step (p : Natural S i) (x : Nat) : Rel (.shift x) i S (Live.later S x) := by
  first | (apply ParametricLive.Natural.step (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Natural.step <;> assumption)

theorem atRel (e : Key m k i j) (X : ObjAt g d k) :
    Rel m 0 (atRole k i X) (atRole k j X) := by
  first | (apply ParametricLive.atRel (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.atRel <;> assumption)

theorem atNatural (k i : Nat) (X : ObjAt g d k) : Natural (atRole k i X) 0 := by
  first | (apply ParametricLive.atNatural (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.atNatural <;> assumption)

abbrev Store (g d : Nat) := ParametricLive.Store (Body g d) g

namespace Store
abbrev mk {g d : Nat} := @ParametricLive.Store.mk (Body g d) g
abbrev root {g d : Nat}  (s : Store g d) := ParametricLive.Store.root s
abbrev atV {g d : Nat}  (s : Store g d) := ParametricLive.Store.atV s
noncomputable abbrev rec {g d : Nat} := @ParametricLive.Store.rec (Body g d) g
noncomputable abbrev recOn {g d : Nat} := @ParametricLive.Store.recOn (Body g d) g
noncomputable abbrev casesOn {g d : Nat} := @ParametricLive.Store.casesOn (Body g d) g
end Store

variable {G H L : Store g d} {R : Nat}

def rise (G : Store g d) (z : Nat) : Store g d :=
  ⟨G.root+z, fun k i => later (G.atV k i) z⟩

def bind (G : Store g d) (k : Nat) (S : View g d k) : Store g d :=
  ⟨G.root, fun j => if e : k = j then fun
    | 0 => e ▸ S
    | i+1 => G.atV j i
    else G.atV j⟩

def plus (G : Store g d) (k : Nat) (X : ObjAt g d k) : Store g d :=
  bind (rise G 1) k (atRole k 0 X)

@[simp] theorem rise0 (G : Store g d) : rise G 0 = G := by
  first | (apply ParametricLive.rise0 (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.rise0 <;> assumption)

theorem riseAdd (G : Store g d) (x y : Nat) : rise (rise G x) y = rise G (x+y) := by
  first | (apply ParametricLive.riseAdd (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.riseAdd <;> assumption)

@[simp] theorem bind0 (G : Store g d) (k : Nat) (A : View g d k) :
    (bind G k A).atV k 0 = A := by
  first | (apply ParametricLive.bind0 (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.bind0 <;> assumption)

@[simp] theorem bindS (G : Store g d) (k : Nat) (A : View g d k) (i : Nat) :
    (bind G k A).atV k (i+1) = G.atV k i := by
  first | (apply ParametricLive.bindS (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.bindS <;> assumption)

theorem bindN (G : Store g d) (A : View g d k) (e : k ≠ j) :
    (bind G k A).atV j = G.atV j := by
  first | (apply ParametricLive.bindN (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.bindN <;> assumption)

abbrev Valid (R : Nat) (G : Store g d) : Prop := ParametricLive.Valid R G

namespace Valid
abbrev mk {g d : Nat} := @ParametricLive.Valid.mk (Body g d) g
abbrev atV {g d : Nat} {R : Nat} {G : Store g d} (s : Valid R G) := ParametricLive.Valid.atV s
noncomputable abbrev rec {g d : Nat} := @ParametricLive.Valid.rec (Body g d) g
noncomputable abbrev recOn {g d : Nat} := @ParametricLive.Valid.recOn (Body g d) g
noncomputable abbrev casesOn {g d : Nat} := @ParametricLive.Valid.casesOn (Body g d) g
end Valid

abbrev Via (m : Link) (R : Nat) (G H : Store g d) : Prop := ParametricLive.Via m R G H

namespace Via
abbrev mk {g d : Nat} := @ParametricLive.Via.mk (Body g d) g
abbrev root {g d : Nat} {m : Link} {R : Nat} {G H : Store g d} (s : Via m R G H) := ParametricLive.Via.root s
abbrev atV {g d : Nat} {m : Link} {R : Nat} {G H : Store g d} (s : Via m R G H) := ParametricLive.Via.atV s
noncomputable abbrev rec {g d : Nat} := @ParametricLive.Via.rec (Body g d) g
noncomputable abbrev recOn {g d : Nat} := @ParametricLive.Via.recOn (Body g d) g
noncomputable abbrev casesOn {g d : Nat} := @ParametricLive.Via.casesOn (Body g d) g
end Via

theorem Valid.grow (h : Valid R G) (e : R ≤ i) : Valid i G := by
  first | (apply ParametricLive.Valid.grow (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Valid.grow <;> assumption)

theorem Valid.self (h : Valid R G) : Via (.shift 0) R G G := by
  first | (apply ParametricLive.Valid.self (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Valid.self <;> assumption)

theorem Valid.rise (h : Valid R G) (x : Nat) : Valid R (Live.rise G x) := by
  first | (apply ParametricLive.Valid.rise (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Valid.rise <;> assumption)

theorem Valid.bind (h : Valid R G) (t : Natural S R) : Valid R (Live.bind G k S) := by
  first | (apply ParametricLive.Valid.bind (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Valid.bind <;> assumption)

theorem Valid.plus (h : Valid R G) (k : Nat) (X : ObjAt g d k) :
    Valid R (Live.plus G k X) := by
  first | (apply ParametricLive.Valid.plus (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Valid.plus <;> assumption)

theorem Via.ext (h : Via m R G H) (e : Ext m n x y) :
    Via n R (rise G x) (rise H y) := by
  first | (apply ParametricLive.Via.ext (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Via.ext <;> assumption)

theorem Via.bind (h : Via m R G H) (r : Rel m R S T) :
    Via m R (Live.bind G k S) (Live.bind H k T) := by
  first | (apply ParametricLive.Via.bind (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Via.bind <;> assumption)

theorem Via.next (h : Via m R G H) {p : Option Nat} :
    Via (.lift p m) R (rise G 1) (rise H 1) := by
  first | (apply ParametricLive.Via.next (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Via.next <;> assumption)

theorem Via.plus (h : Via m R G H) (k : Nat) (X : ObjAt g d k)
    (p : Bool := false) :
    Via (liftAt m p (k+1)) R (Live.plus G k X) (Live.plus H k X) := by
  first | (apply ParametricLive.Via.plus (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Via.plus <;> assumption)

theorem Valid.shift (h : Valid R G) (x : Nat) : Via (.shift x) R G (Live.rise G x) := by
  first | (apply ParametricLive.Valid.shift (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Valid.shift <;> assumption)

def mapD (b : Body g d) : (k : Nat) → View g d k → View g d k → Demand g d := ParametricLive.mapD (ParametricRealize.rawModeRuntime b).toRuntime

theorem mapReady (p : Holds S i) (q : Holds T j) :
    Ready (mapD b k S T) (max i j+2) := by
  first | (apply ParametricLive.mapReady (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.mapReady <;> assumption)

theorem mapDuo {P Q : View g d k} (p : Rel m i S P) (q : Rel m j T Q) :
    Duo m (max i j+2) (mapD b k S T) (mapD b k P Q) := by
  first | (apply ParametricLive.mapDuo (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.mapDuo <;> assumption)

def pivot (k : Nat) (Y : ObjAt g d k) := atRole k 0 Y

def shell (b : Body g d) (k : Nat) (U : View g d k) (Y : ObjAt g d k) (A : Demand g d) :=
  Arr b (mapD b k U (pivot k Y)) (Arr b (mapD b k (pivot k Y) U) A)

def shield (b : Body g d) (k : Nat) (F : View g d (k+1)) (U : View g d k) :=
  All b fun Y : ObjAt g d k => shell b k (later U 1) Y (F 0 Y)

theorem shellReady (p : Holds S i) (q : Ready A i) (Y : ObjAt g d k) :
    Ready (shell b k S Y A) (i+4) := by
  first | (apply ParametricLive.shellReady (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.shellReady <;> assumption)

theorem shellDuo (p : Rel (.lift none m) i S T) (q : Duo (.lift none m) i A B)
    (Y : ObjAt g d k) :
    Duo (.lift none m) (i+4) (shell b k S Y A) (shell b k T Y B) := by
  first | (apply ParametricLive.shellDuo (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.shellDuo <;> assumption)

theorem shieldReady {F : View g d (k+1)} (p : Holds S i) (q : Holds F i) :
    Ready (shield b k F S) (i+5) := by
  first | (apply ParametricLive.shieldReady (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.shieldReady <;> assumption)

theorem shieldDuo {F H : View g d (k+1)} (p : Rel m i S T) (q : Rel m i F H) :
    Duo m (i+5) (shield b k F S) (shield b k H T) := by
  first | (apply ParametricLive.shieldDuo (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.shieldDuo <;> assumption)

end Aperture.Graded.Live
