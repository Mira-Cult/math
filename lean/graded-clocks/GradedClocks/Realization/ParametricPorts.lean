import GradedClocks.Realization.ParametricInterp

/-! The two directions of a literal marked opening. The source has one
more component than the target. On the distinguished arm use the stored
role and the exact lower-colour pin, not a uniform untyped drop. -/
namespace Aperture.Graded.ParametricLive
open Aperture.Graded.Raw
open Aperture.Graded.ParametricRealize (Runtime Demand At Arr All Closed Wraps Maps Cast Saved Payload Slot)
open Aperture.Tier (Ty Obj Rename lift under bump rename lower raised localCut operand argOperand inst)
open Aperture.Tier.Factor (Cut)
open Aperture.Tier.Scan (ht)

variable {ι : Type} {g d i R j k c z : Nat} {b : Runtime ι g d} {m n : Link} {a u v : Ty}
  {A B C D : Demand ι g} {G H L : Store ι g} {S T U : View ι g k}
open Aperture.Tier.Factor (mark active)

variable {w v' : Cut}

theorem boost (h : Cast b z w i i A B) (e : i ≤ j) : Cast b z w j j A B where
  src a f := h.src (Nat.le_trans e a) f
  dst a f := h.dst (Nat.le_trans e a) f
  moves a f := h.moves (Nat.le_trans e a) (Nat.le_trans e f)

theorem blankCast (p : Ready A i) (q : Ready B i) (h : Duo (gap z) i B A) :
    Cast b z .blank i i A B :=
  ⟨p.wrap,q.wrap,fun e _ _ => ⟨ParametricRealize.blank (h e).2, ParametricRealize.blank (h e).1⟩⟩

def depth : Nat → Nat → Nat
  | 0, z => z
  | _+1, z => z+1

def Ports (b : Runtime ι g d) (z : Nat) (w : Cut) (i : Nat) (S T : View ι g k) :=
  ∀ Y, Cast b (depth k z) w i i (S 0 Y) (T 0 Y)

theorem Ports.grow (h : Ports b z w i S T) (e : i ≤ j) :
    Ports b z w j S T := fun Y => boost (h Y) e

theorem Ports.blank (p : Holds S i) (q : Holds T i) (h : Rel (gap z) i T S) :
    Ports b z .blank i S T := by
  intro Y
  apply blankCast (p _ _) (q _ _)
  cases k with
  | zero => exact h.pair Y
  | succ k => exact h.pair Y

theorem Ports.map {X Y : View ι g k} (p : Ports b z w i S T) (q : Ports b z v' i X Y) :
    Cast b z (Cut.map k w v') (i+2) (i+2) (mapD b k S X) (mapD b k T Y) := by
  cases k with
  | zero =>
    simp only [Cut.map,ite_true]
    exact boost ((p ()).arr (q ())) (by omega)
  | succ k =>
    simp only [Cut.map,Nat.succ_ne_zero,ite_false]
    exact .all fun Z => boost ((p Z).arr (q Z)) (by omega)

theorem laterRole (k i z : Nat) (Y : ObjAt ι g k) :
    later (atRole k i Y) z = atRole k (i+z) Y := by
  funext x X; cases k <;> simp only [later,atRole,Nat.add_assoc]

def slot (p : Ready A i) : ParametricRealize.Slot ι g :=
  ⟨Saved A,fun h f => ⟨f.1,p.closed h f.2⟩⟩

def save : {k : Nat} → {S : View ι g k} → Natural S i → ObjAt ι g k
  | 0, _, p => slot (p.good 0 ())
  | _+1, _, p => fun Y => slot (p.good 0 Y)

theorem hit (p : Natural S i) (z : Nat) :
    Ports b z (.hit k) i (atRole k z (save p)) (later S z) := by
  intro Y
  have q := p.related (extShift z) true Y
  have r : Wraps i (S z Y) := (p.good z Y).wrap
  cases k with
  | zero =>
    have a := ParametricRealize.marked (b:=b) (c:=0) (z:=z) (by simp) r
      (fun h => (q h).1) (fun h => (q h).2)
    cases Y; exact ⟨fun _ e => ParametricRealize.atomWrap (Nat.zero_le _) e,a.dst,fun _ e => a.moves (Nat.zero_le _) e⟩
  | succ k =>
    have a := ParametricRealize.marked (b:=b) (c:=k+1) (z:=z+1) (by simp) r
      (fun h => (q h).1) (fun h => (q h).2)
    exact ⟨fun _ e => ParametricRealize.atomWrap (Nat.zero_le _) e,a.dst,fun _ e => a.moves (Nat.zero_le _) e⟩

def Cross (b : Runtime ι g d) (z : Nat) (w : Cut) (i : Nat) (S T : View ι g k) :=
  ∀ x, Ports b (z+x) w i (later S x) (later T x)

theorem Cross.port (h : Cross b z w i S T) : Ports b z w i S T := by
  simpa using h 0

theorem Cross.next (h : Cross b z w i S T) :
    Cross b (z+1) w i (later S 1) (later T 1) := by
  intro x; rw [laterAdd,laterAdd,Nat.add_assoc]; exact h (1+x)

theorem extMore (z x : Nat) : Ext (gap z) (gap (z+x)) x x := by
  induction x with
  | zero => exact Ext.refl _
  | succ x ih => exact Ext.next ih

theorem Cross.blank (p : Natural S i) (q : Natural T i) (h : Rel (gap z) i T S) :
    Cross b z .blank i S T :=
  fun x => Ports.blank (p.later x).good (q.later x).good (Rel.ext h (extMore z x))

theorem Cross.hit (p : Natural S i) : Cross b 0 (.hit k) i (pivot k (save p)) S := by
  intro x; rw [pivot,laterRole,Nat.zero_add]; exact ParametricLive.hit p x

theorem Cross.pivot (k : Nat) (Y : ObjAt ι g k) :
    Cross b (z+1) .blank i (ParametricLive.pivot k Y) (ParametricLive.pivot k Y) := by
  have p := (atNatural _ 0 Y).grow (Nat.zero_le i)
  exact .blank p p (Rel.grow (atRel (here _ _) _) (Nat.zero_le _))

def pick (j c k i : Nat) := if j = k ∧ c = i then Cut.hit k else .blank

structure Passage (b : Runtime ι g d) (z R j c : Nat) (G H : Store ι g) : Prop where
  root : Key (gap z) 0 H.root G.root
  cell : ∀ k i, Cross b z (pick j c k i) R (G.atV k i) (H.atV k i)

theorem Passage.hide (h : Passage b z R j c G H) :
    Passage b (z+1) R j c (rise G 1) (rise H 1) :=
  ⟨h.root.succ,fun k i => (h.cell k i).next⟩

theorem Passage.plus (h : Passage b z R j c G H) (k : Nat) (Y : ObjAt ι g k) :
    Passage b (z+1) R j (raised j c k) (ParametricLive.plus G k Y) (ParametricLive.plus H k Y) := by
  refine ⟨h.root.succ,?_⟩
  intro l i; unfold ParametricLive.plus
  by_cases e : k = l
  · subst l
    cases i with
    | zero =>
      rw [bind0,bind0]
      have p : pick j (raised j c k) k 0 = .blank := by
        by_cases w : j = k <;> simp [pick,raised,w]
      rw [p]; exact Cross.pivot _ _
    | succ i =>
      rw [bindS,bindS]
      have p : pick j (raised j c k) k (i+1) = pick j c k i := by
        by_cases w : j = k <;> simp [pick,raised,w]
      rw [p]; exact h.hide.cell _ _
  · rw [bindN _ _ e,bindN _ _ e]
    have p : pick j (raised j c k) l i = pick j c l i := by
      by_cases w : j = l
      · subst l; simp [pick,raised,Ne.symm e]
      · simp [pick,w]
    rw [p]; exact h.hide.cell _ _

theorem passage (p : Valid R G) (q : Natural S R) :
    Passage b 0 R k 0 (plus G k (save q)) (bind G k S) := by
  have e := p.shift 1
  refine ⟨e.root,?_⟩
  intro l i; unfold plus
  by_cases a : k = l
  · subst l
    cases i with
    | zero =>
      rw [bind0,bind0]
      simp only [pick,ite_true,and_self]
      exact Cross.hit q
    | succ i =>
      rw [bindS,bindS]
      simp only [pick,Nat.zero_ne_add_one,and_false,ite_false]
      exact .blank ((p.rise 1).atV _ _) (p.atV _ _) (e.atV _ _)
  · rw [bindN _ _ a,bindN _ _ a]; simp only [pick,a,false_and,ite_false]
    exact .blank ((p.rise 1).atV _ _) (p.atV _ _) (e.atV _ _)

theorem mapShell {P Q : View ι g k} {w u t : Cut}
    (f : Ports b z w i S T) (e : Ports b z u i P Q) (r : Cast b z t i i A B) :
    Cast b z (.arr (Cut.map k w u) (.arr (Cut.map k u w) t)) (i+4) (i+4)
      (Arr b (mapD b k S P) (Arr b (mapD b k P S) A))
      (Arr b (mapD b k T Q) (Arr b (mapD b k Q T) B)) :=
  boost ((f.map e).arr ((e.map f).arr r)) (by omega)

theorem cast (u : Ty) (h : Passage b z R j c G H) :
    Cast b z (mark j c u) (ht u + R) (ht u + R) (interp b u G) (interp b u H) := by
  induction u generalizing z c G H with
  | ground =>
    exact boost (ParametricRealize.unmarked h.root.2 h.root.1 (by simp) (by simp)) (Nat.zero_le _)
  | var i => exact boost ((h.cell 0 i).port ()) (by simp [ht])
  | arr u v f g => exact boost ((f h).arr (g h)) (by rw [ht]; omega)
  | all k u ih =>
    exact boost (.all fun X => ih (h.plus k X)) (by rw [ht]; omega)
  | app k f u ih =>
    have p : Ports b (z+1) (mark j (localCut j c k) u) (ht u + R)
        (later (arg b k u G) 1) (later (arg b k u H) 1) := by
      unfold arg; rw [← packShift,← packShift]
      intro X
      cases k with
      | zero => simp only [pack,rise0]; exact ih h.hide
      | succ k => simp only [pack,rise0]; exact ih (h.hide.plus k X)
    have r := (h.cell (k+1) f).port.grow (Nat.le_add_left R (ht u))
    rw [interp,interp,mark,shield,shield]
    exact boost (.all fun Y => mapShell p (Cross.pivot _ Y).port (r Y)) (by rw [ht]; omega)

theorem castActive {V : View ι g k} (p : Valid R G) (q : Natural S R)
    (r : Natural V R) (a : Ty) :
    Cast b 0 (active k a) ((ht a + R)+4) ((ht a + R)+4)
      (shell b k (later V 1) (save q) (interp b a (plus G k (save q))))
      (Arr b (mapD b k V S) (Arr b (mapD b k S V) (interp b a (bind G k S)))) := by
  have x : Ports b 0 .blank R (later V 1) V :=
    .blank (r.later 1).good r.good (r.step 1)
  have y : Ports b 0 (.hit k) R (pivot k (save q)) S := (Cross.hit q).port
  exact mapShell (x.grow (Nat.le_add_left R (ht a))) (y.grow (Nat.le_add_left R (ht a)))
    (cast a (passage p q))

end Aperture.Graded.ParametricLive
