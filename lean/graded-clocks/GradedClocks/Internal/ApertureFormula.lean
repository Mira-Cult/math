import GradedClocks.Internal.ApertureSupremum
/-! A specific arithmetic representation for the bridge. Only numbers
and reals occur in the generated formulas, even though checked proofs
may use all three sorts. The semantics here is for this sublanguage. -/
namespace Aperture.Formula
open Z3Source Bridge
abbrev Val := Nat → Nat
abbrev Sets := Nat → Nat → Prop

def push {A : Type} (x : A) (v : Nat → A) : Nat → A
  | 0 => x
  | i+1 => v i

def num (v : Val) : NumTm → Nat
  | .zero => 0
  | .var i => v i
  | .succ t => num v t + 1
  | .add t u => num v t + num v u
  | .mul t u => num v t * num v u

def holds (v : Val) (S : Sets) : Fm → Prop
  | .eq .nat (.num x) (.num y) => num v x = num v y
  | .mem .nat (.num t) (.setVar .nat i) => S i (num v t)
  | .neg a => ¬holds v S a
  | .imp a b => holds v S a → holds v S b
  | .and a b => holds v S a ∧ holds v S b
  | .or a b => holds v S a ∨ holds v S b
  | .ex .nat a => ∃ x, holds (push x v) S a
  | .all .nat a => ∀ x, holds (push x v) S a
  | .all (.set .nat) a => ∀ X, holds v (push X S) a
  | _ => False

def pair (x y : Nat) := (x+y)*(x+y)+x

theorem pairInj {x y i j : Nat} (h : pair x y = pair i j) : x = i ∧ y = j := by
  unfold pair at h
  have le (a b : Nat) (e : a < b) : a*a + a < b*b := by
    have h1 := Nat.mul_le_mul (Nat.succ_le_of_lt e) (Nat.succ_le_of_lt e)
    simp only [Nat.succ_mul,Nat.mul_succ] at h1
    omega
  rcases Nat.lt_trichotomy (x+y) (i+j) with l|e|l
  · have := le _ _ l; omega
  · rw [e] at h; omega
  · have := le _ _ l; omega

def shift : Nat → NumTm → NumTm
  | 0, t => t
  | n+1, t => (shift n t).lift 0

theorem liftNum (x : Nat) (v : Val) (t : NumTm) :
    num (push x v) (t.lift 0) = num v t := by
  induction t <;> simp_all [NumTm.lift,num,push]

def extend : (n : Nat) → (Fin n → Nat) → Val → Val
  | 0, _, v => v
  | n+1, f, v => push (f 0) (extend n (fun i => f i.succ) v)

theorem extendFin {n : Nat} (f : Fin n → Nat) (v : Val) (i : Fin n) :
    extend n f v i = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (fun j => f j.succ) i

theorem shiftNum (n : Nat) (f : Fin n → Nat) (v : Val) (t : NumTm) :
    num (extend n f v) (shift n t) = num v t := by
  induction n with
  | zero => rfl
  | succ n ih => rw [extend,shift,liftNum,ih]

def exVec : Nat → Fm → Fm
  | 0, t => t
  | n+1, t => exVec n (.ex .nat t)

theorem exVecSpec (n : Nat) (v : Val) (S : Sets) (t : Fm) :
    holds v S (exVec n t) ↔ ∃ f, holds (extend n f v) S t := by
  induction n generalizing t with
  | zero =>
    exact ⟨fun h => ⟨Fin.elim0,h⟩,fun ⟨_,h⟩ => h⟩
  | succ n ih =>
    rw [exVec,ih]
    constructor
    · rintro ⟨f,h⟩
      obtain ⟨x,hx⟩ := h
      exact ⟨cons x f,hx⟩
    · rintro ⟨f,h⟩
      exact ⟨fun i => f i.succ,f 0,h⟩

def conjunction : (n : Nat) → (Fin n → Fm) → Fm
  | 0, _ => .truth
  | n+1, f => .and (f 0) (conjunction n (fun i => f i.succ))

theorem conjunctionSpec (n : Nat) (v : Val) (S : Sets) (f : Fin n → Fm) :
    holds v S (conjunction n f) ↔ ∀ i, holds v S (f i) := by
  induction n with
  | zero => simp [conjunction,Fm.truth,holds]
  | succ n ih =>
    rw [conjunction,holds,ih]
    exact ⟨fun h i => Fin.cases h.1 h.2 i,fun h => ⟨h 0,fun i => h i.succ⟩⟩

abbrev Terms (n : Nat) := Fin n → NumTm

def terms {n} (x : NumTm) (xs : Terms n) : Terms (n+1) := Fin.cases x xs

def represent {n} : PR n → Terms n → NumTm → Fm
  | .zero, _, y => .eqN y .zero
  | .succ, xs, y => .eqN y (.succ (xs 0))
  | .proj i, xs, y => .eqN y (xs i)
  | .comp (m := m) f gs, xs, y =>
    exVec m (.and
      (conjunction m fun i => represent (gs i) (fun j => shift m (xs j)) (.var i))
      (represent f (fun i => .var i) (shift m y)))
  | .recN b f, xs, y =>
    let base := Fm.all .nat (.imp
      (represent b (fun j => shift 1 (xs j.succ)) (.var 0)) (graph .zero (.var 0)))
    let step := Fm.all .nat (.all .nat (.all .nat (.imp
      (.and (graph (.var 2) (.var 1))
        (represent f (terms (.var 1) (terms (.var 2) (fun j => shift 3 (xs j.succ)))) (.var 0)))
      (graph (.succ (.var 2)) (.var 0)))))
    .all .real (.imp (.and base step) (graph (xs 0) y))

def vals {n} (v : Val) (xs : Terms n) := fun i => num v (xs i)

theorem valsTerms {n} (v : Val) (x : NumTm) (xs : Terms n) :
    vals v (terms x xs) = cons (num v x) (vals v xs) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem recursion (b : Nat) (f : Nat → Nat → Nat) (n y : Nat) :
    (∀ X : Nat → Prop,
      (∀ z, z = b → X (pair 0 z)) ∧
      (∀ i r z, X (pair i r) ∧ z = f i r → X (pair (i+1) z)) →
      X (pair n y)) ↔ y = Nat.rec b f n := by
  constructor
  · intro h
    let R : Nat → Nat := fun i => Nat.rec b f i
    have e := h (fun p => ∃ j, p = pair j (R j)) (by
      constructor
      · rintro z rfl; exact ⟨0,rfl⟩
      · rintro i r z ⟨⟨j,eq⟩,rfl⟩
        obtain ⟨rfl,rfl⟩ := pairInj eq
        exact ⟨i+1,rfl⟩)
    obtain ⟨j,hj⟩ := e
    obtain ⟨rfl,e⟩ := pairInj hj
    exact e
  · rintro rfl X ⟨base,step⟩
    induction n with
    | zero => exact base b rfl
    | succ i ih => exact step i _ _ ⟨ih,rfl⟩

theorem correct {n} (p : PR n) (v : Val) (S : Sets) (xs : Terms n) (y : NumTm) :
    holds v S (represent p xs y) ↔ num v y = p.eval (vals v xs) := by
  induction p generalizing v S y with
  | zero | proj | succ => rfl
  | @comp n m f gs hf hg =>
    rw [represent,exVecSpec,PR.eval]
    simp only [holds,conjunctionSpec,hf,hg,shiftNum,num,extendFin]
    have h (g : Fin m → Nat) :
        vals (extend m g v) (fun j => shift m (xs j)) = vals v xs :=
      funext fun _ => shiftNum _ _ _ _
    have e (g : Fin m → Nat) : vals (extend m g v) (fun j : Fin m => .var j) = g :=
      funext fun _ => extendFin _ _ _
    simp only [h,e]
    constructor
    · rintro ⟨z,eq,hz⟩
      rw [← funext eq]
      exact hz
    · intro r
      exact ⟨_,fun _ => rfl,r⟩
  | @recN n b f hb hf =>
    rw [represent,PR.eval]
    simp only [holds,graph,Fm.memN,hb,hf,valsTerms,shift,num,push]
    unfold vals
    simp only [liftNum]
    exact recursion (b.eval fun j => num v (xs j.succ)) (fun i r => f.eval (cons r (cons i fun j => num v (xs j.succ)))) (num v (xs 0)) (num v y)

def formula : Representation := fun p => represent p
  (terms (.var 0) (terms (.var 1) Fin.elim0)) (.succ .zero)

theorem formulaSpec (e : PR 2) (v : Val) (S : Sets) :
    holds v S (formula e) ↔ test e (v 0) (v 1) = 1 := by
  rw [formula,correct,valsTerms,valsTerms]
  have empty : vals v (Fin.elim0 : Terms 0) = Fin.elim0 := funext fun i => Fin.elim0 i
  rw [empty]
  exact eq_comm

def Total (X : Nat → Prop) :=
  (∀ i, ∃ x, X (pair i x)) ∧ ∀ i x y, X (pair i x) ∧ X (pair i y) → x = y

theorem wellOrderFormula (e : PR 2) (v : Val) (S : Sets) :
    holds v S (WO (formula e)) ↔
      ∀ g : Nat → Nat, ∃ i, test e (g (i+1)) (g i) ≠ 1 := by
  change (∀ X, Total X → ∃ i x y, X (pair i x) ∧ X (pair (i+1) y) ∧
    ¬ holds (push y (push x (push i v))) (push X S) (formula e)) ↔ _
  constructor
  · intro h g
    let X := fun p => ∃ j, p = pair j (g j)
    have funGraph {i x} (hx : X (pair i x)) : x = g i := by
      obtain ⟨j,hj⟩ := hx
      obtain ⟨rfl,hx⟩ := pairInj hj
      exact hx
    have tx : Total X :=
      ⟨fun i => ⟨g i,i,rfl⟩,fun _ _ _ q => (funGraph q.1).trans (funGraph q.2).symm⟩
    obtain ⟨i,x,y,ex,ey,bad⟩ := h X tx
    rw [formulaSpec,funGraph ex,funGraph ey] at bad
    exact ⟨i,bad⟩
  · intro h X tx
    let g (i : Nat) := Classical.choose (tx.1 i)
    have ok (i) : X (pair i (g i)) := Classical.choose_spec (tx.1 i)
    obtain ⟨i,bad⟩ := h g
    refine ⟨i,g i,g (i+1),ok i,ok (i+1),?_⟩
    rw [formulaSpec]
    exact bad

#print axioms correct
#print axioms wellOrderFormula
end Aperture.Formula

