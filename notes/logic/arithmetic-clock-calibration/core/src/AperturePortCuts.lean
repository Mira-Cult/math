import AperturePortRows
import AperturePortSegment

/-! A cut of the universal row order at (i,j) has all rows below i,
followed by j points. If the cut is infinite then i is positive.
Use the first j raw numbers for the terminal points, and clip the
remaining row function into the first i rows. -/
namespace Aperture.PositivePort.Rows
open Bridge Code Batch Descent Tree Segment
variable {A W : Order} {k : Nat}

def Grid (W : Order) := ∀ y x, W.lt y x ↔ Less first y x

theorem enc (a b c : Nat) : encode a b < encode a c ↔ b < c := by
  unfold encode
  have inc : b ≤ c → tri (a+b) ≤ tri (a+c) := fun h => triMono _ _ (by omega)
  have rev : c ≤ b → tri (a+c) ≤ tri (a+b) := fun h => triMono _ _ (by omega)
  omega

theorem row (w : Grid W) (a b c d : Nat) : W.lt (encode a b) (encode c d) ↔
    a < c ∨ a=c ∧ b<d := by
  rw [w,Less,runFirst,runFirst,decoded,decoded]
  dsimp only
  by_cases h : a=c
  · subst c;rw [enc]
  · simp [h]

theorem finite (n : Nat) (f : Nat → Nat) (b : ∀ x, f x < n)
    (i : ∀ x y, f x = f y → x=y) : False := by
  induction n generalizing f with
  | zero => exact (Nat.not_lt_zero _ (b 0)).elim
  | succ n ih =>
    by_cases h : ∃ x, f x = n
    · obtain ⟨x,e⟩ := h
      apply ih (fun y => f (x+1+y))
      · intro y
        have u := b (x+1+y)
        have v : f (x+1+y) ≠ n := fun a => (by have := i _ _ (a.trans e.symm);omega)
        omega
      · intro y z u
        have := i _ _ u;omega
    · exact ih f (fun x => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (b x))
        (fun e => h ⟨x,e⟩)) i

theorem infiniteCut (t : Block A W) (w : Grid W) {a b}
    (h : Same (descent A) (position W (encode a b))) : 0 < a := by
  by_cases u : a = 0
  · subst a
    have v : ∀ x, (decode (t.seq x)).1 = 0 ∧ (decode (t.seq x)).2 < b := by
      intro x
      have o := t.last h x
      have e := (row w (decode (t.seq x)).1 (decode (t.seq x)).2 0 b).mp (by
        rw [encoded]; exact o)
      omega
    exfalso
    apply finite b (fun x => (decode (t.seq x)).2) (fun x => (v x).2)
    intro x y q
    apply inject t.strict
    calc
      _ = encode (decode (t.seq x)).1 (decode (t.seq x)).2 := (encoded _).symm
      _ = encode (decode (t.seq y)).1 (decode (t.seq y)).2 := by rw [(v x).1,(v y).1,q]
      _ = _ := encoded _
  · omega

def clip (a b : Nat) : PR 1 :=
  let y : PR 1 := .proj 0
  let f := Code.one first (sub y (constant b))
  ltIf y (constant b) (constant a) (ltIf f (constant a) f (constant (a-1)))

theorem clipAt (a b x : Nat) : unary (clip a b) x =
    if x < b then a else
      if (decode (x-b)).1 < a then (decode (x-b)).1 else a-1 := by
  rw [unary,clip]
  simp only [runLt,evProj,runConstant,runOne,runSub,runFirst]
  rfl

theorem clipped (a b : Nat) (ha : 0<a) (x) :
    unary (clip a b) x < a ∨ unary (clip a b) x = a ∧ x < b := by
  rw [clipAt]; split
  · omega
  · split <;> omega

def toCut (a b x : Nat) := encode (unary (clip a b) x) x

def fromCut (a b y : Nat) :=
  if (decode y).1 < a then b + encode (decode y).1 (decode y).2 else (decode y).2

theorem rowAt {a b i j} (h : i < a ∨ i=a ∧ j<b) :
    unary (clip a b) (fromCut a b (encode i j)) = i := by
  rw [fromCut,decoded]
  dsimp only
  rcases h with e|⟨rfl,e⟩
  · rw [ite_eq_left e,clipAt,ite_eq_right (by omega : ¬ b+encode i j < b),
      Nat.add_sub_cancel_left,decoded]
    exact ite_eq_left e
  · rw [ite_eq_right (Nat.lt_irrefl _),clipAt,ite_eq_left e]

theorem cutMap (w : Grid W) (a b : Nat) {x y} (u : W.lt x (encode a b))
    (v : W.lt y (encode a b)) (r : W.lt x y) :
    Less (clip a b) (fromCut a b x) (fromCut a b y) := by
  obtain ⟨i,j,e⟩ : ∃ i j, x = encode i j := ⟨_,_,(encoded x).symm⟩
  obtain ⟨l,m,f⟩ : ∃ l m, y = encode l m := ⟨_,_,(encoded y).symm⟩
  subst x; subst y
  rw [row w] at u v r
  rw [Less,rowAt u,rowAt v]
  rcases r with t|⟨rfl,t⟩
  · exact .inl t
  · right; refine ⟨rfl,?_⟩
    simp only [fromCut,decoded]
    split
    · have z := (enc i _ _).mpr t; omega
    · exact t

theorem small (g : 2 ≤ k) (w : Grid W) (e : Earlier (descent A) (descent W)) :
    ∃ i : Levels.Present k, Same (descent A) (descent (Levels.order i)) := by
  obtain ⟨z,h⟩ := (initial W _).mp e
  obtain ⟨a,b,rfl⟩ : ∃ a b, z = encode a b := ⟨_,_,(encoded z).symm⟩
  obtain ⟨t⟩ := starts e.le
  have ha := infiniteCut t w h
  obtain ⟨i,r⟩ := presentation g (clip a b)
  have up : Up A (Levels.order i) (fun x => fromCut a b (t.seq x)) := by
    intro x y q
    exact (r _ _).mpr (cutMap w a b (t.last h _) (t.last h _) (t.strict q))
  have dn : Up (Levels.order i) W (toCut a b) := by
    intro x y q
    exact (row w _ _ _ _).mpr ((r _ _).mp q)
  obtain ⟨_,v⟩ := t.inverse _ dn
    (fun x => t.all h ((row w _ _ _ _).mpr (clipped a b ha x)))
  exact ⟨i,Segment.fits up,Segment.fits v⟩

end Aperture.PositivePort.Rows
