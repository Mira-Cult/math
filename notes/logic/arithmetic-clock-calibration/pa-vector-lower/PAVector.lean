import AperturePR
/-! The pairing already used for finite histories gives *all* and *only*
finite-support vectors, with no separate length field or malformed codes:
zero is exactly the pair (0,0); every other code has a smaller tail. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary.Fib

open Aperture.Bridge Aperture.Batch Aperture.Code

namespace Coeff

def cut (x : Nat) := (decode x).2
def head (x : Nat) := (decode x).1
theorem cutSmall {x : Nat} (p : x ≠ 0) : cut x < x := by
  have h := encoded x
  cases q : decode x with
  | mk a b =>
    simp only [q,encode] at h
    simp only [cut,q]
    cases r : a + b with
    | zero => omega
    | succ _ => rw [r,tri] at h; omega

def seek (x : Nat) (i : Nat) : Nat := Nat.rec x (fun _ y => cut y) i
def atIndex (x i : Nat) := head (seek x i)
theorem seek_tail (x i : Nat) : seek x (i+1) = seek (cut x) i := by
  induction i with
  | zero => rfl
  | succ n h => exact congrArg cut h

@[simp] theorem at_zero (x : Nat) : atIndex x 0 = head x := rfl
@[simp] theorem at_next (x i : Nat) : atIndex x (i+1) = atIndex (cut x) i :=
  congrArg head (seek_tail ..)
@[simp] theorem head_pair (d x : Nat) : head (encode d x) = d := by rw [head,decoded]
@[simp] theorem cut_pair (d x : Nat) : cut (encode d x) = x := by rw [cut,decoded]
@[simp] theorem empty (i : Nat) : atIndex 0 i = 0 := by
  induction i with
  | zero => rfl
  | succ i h => rw [at_next]; exact h

theorem finite {x i : Nat} (h : x ≤ i) : atIndex x i = 0 := by
  induction i generalizing x with
  | zero => rw [Nat.eq_zero_of_le_zero h]; rfl
  | succ i s =>
    by_cases p : x=0
    · rw [p,empty]
    rw [at_next]
    exact s (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (cutSmall p) h))

def pack (f : Nat → Nat) : Nat → Nat
 | 0 => 0
 | n+1 => encode (f 0) (pack (fun i => f (i+1)) n)

theorem covers (f : Nat → Nat) (m : Nat) (p : ∀ i, m ≤ i → f i = 0) :
    ∀ i, atIndex (pack f m) i = f i := by
  induction m generalizing f with
  | zero => exact fun i => (empty i).trans (p i (Nat.zero_le _)).symm
  | succ m u =>
    intro i
    cases i with
    | zero => simp [pack]
    | succ i =>
      rw [pack,at_next,cut_pair]
      exact u _ (fun j t => p _ (Nat.succ_le_succ t)) i

theorem unique {x y : Nat} (e : ∀ i, atIndex x i = atIndex y i) : x=y := by
  suffices h : ∀ m x y, x≤m → y≤m → (∀ i, atIndex x i = atIndex y i) → x=y by
    exact h (x+y) _ _ (by omega) (by omega) e
  intro m
  induction m with
  | zero => intro x y a b _; omega
  | succ m s =>
    intro x y a b d
    have t (z : Nat) (k : z ≤ m+1) : cut z ≤ m := by
      by_cases u : z=0
      · subst z; exact Nat.zero_le _
      · have := cutSmall u; omega
    have r := s _ _ (t _ a) (t _ b) (fun i => by simpa using d (i+1))
    have p : head x = head y := d 0
    exact (encoded x).symm.trans ((congr (congrArg encode p) r).trans (encoded y))

def body : PR 2 := .recN (.proj 0) (one second (.proj 0))
def read : PR 2 := one first body

theorem runBody (i x : Nat) : test body i x = seek x i := by
  induction i with
  | zero => rfl
  | succ i h =>
    change (one second (.proj 0) : PR 3).eval (cons (test body i x) (cons i (cons x Fin.elim0))) = _
    rw [runOne,runSecond,h]
    rfl

theorem runRead (i x : Nat) : test read i x = atIndex x i := by
  unfold read test
  rw [runOne,runFirst]
  exact congrArg head (runBody ..)
end Coeff
namespace Code

open Aperture.Bridge Aperture.Code Coeff
variable {n : Nat}

def scan (p : PR (n+1)) : PR (n+1) :=
  .recN .zero (chooseZero (.comp p (fun j => .proj j.succ)) (.proj 0) (inc .zero))

theorem scan_ok (p : PR (n+1)) (m : Nat) (xs : Fin n → Nat) :
    (scan p).eval (cons m xs) ≠ 0 ↔ ∃ i, i < m ∧ p.eval (cons i xs) ≠ 0 := by
  have f : ∀ r i, (fun j : Fin (n+1) => (cons r (cons i xs)) j.succ) = cons i xs :=
    fun _ _ => funext fun _ => rfl
  induction m with
  | zero => simp [scan, PR.eval,cons]; rfl
  | succ m h =>
    change (chooseZero (.comp p (fun j => .proj j.succ)) (.proj 0) (inc (.zero)) : PR (n+2)).eval
      (cons ((scan p).eval (cons m xs)) (cons m xs)) ≠ 0 ↔ _
    rw [runChoose,runInc,PR.eval]
    simp only [PR.eval, f,show ∀ x l, cons (n:=n+1) x l 0 = x from fun _ _ => rfl]
    by_cases g : p.eval (cons m xs) = 0
    · rw [ite_eq_left g]
      apply Iff.trans h
      exact ⟨fun ⟨i,u,v⟩ => ⟨i,by omega,v⟩,fun ⟨i,u,v⟩ => ⟨i,
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ u) (by rintro rfl; contradiction),v⟩⟩
    rw [ite_eq_right g]
    exact ⟨fun _ => ⟨m,by omega,g⟩,fun _ => by decide⟩

def three (p : PR 3) (x y z : PR n) :=
  PR.comp p (Fin.cases x (Fin.cases y (fun _ => z)))

def tri (p : PR 3) (x y z : Nat) := p.eval (cons x (cons y (cons z Fin.elim0)))

theorem runThree (p : PR 3) (x y z : PR n) (xs) :
    (three p x y z).eval xs = tri p (x.eval xs) (y.eval xs) (z.eval xs) := by
  unfold three tri
  rw [PR.eval]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun k => ?_) j
  · rfl
  refine Fin.cases ?_ (fun a => Fin.elim0 a) k
  rfl

def natLT : PR 2 := ltIf (.proj 0) (.proj 1) (inc .zero) .zero
theorem runNat (x y : Nat) : test natLT x y ≠ 0 ↔ x < y := by
  unfold test natLT
  rw [runLt]
  change (if x < y then 1 else 0) ≠ 0 ↔ _
  split <;> simp_all

def escaped (r : PR 2) : PR 4 :=
  let i : PR 4 := .proj 0
  chooseZero (two r (.proj 1) i) .zero
    (eqIf (two Coeff.read i (.proj 2)) (two Coeff.read i (.proj 3)) .zero (inc .zero))

def region (r : PR 2) : PR 3 :=
  let x : PR 3 := .proj 1
  let y : PR 3 := .proj 2
  chooseZero (.comp (scan (escaped r)) (Fin.cases (add x y) (fun j => .proj j))) (inc .zero) .zero

def agree (r : PR 2) (a x y : Nat) :=
  ∀ j, test r a j ≠ 0 → atIndex x j = atIndex y j

theorem runEscaped (r : PR 2) (i a x y : Nat) :
    (escaped r).eval (cons i (cons a (cons x (cons y Fin.elim0)))) ≠ 0 ↔
      test r a i ≠ 0 ∧ atIndex x i ≠ atIndex y i := by
  unfold escaped
  simp only [runChoose,runEq,runTwo,runRead,runInc]
  change (if test r a i = 0 then 0 else if atIndex x i = atIndex y i then 0 else 1) ≠ 0 ↔ _
  split <;> simp_all

theorem runRegion (r : PR 2) (a x y : Nat) :
    tri (region r) a x y ≠ 0 ↔ agree r a x y := by
  let xs := cons a (cons x (cons y Fin.elim0))
  let args : Fin 4 → PR 3 := Fin.cases (add (.proj 1) (.proj 2)) (fun j => .proj j)
  have aux :
      (fun i : Fin 4 => (args i).eval xs)
        = cons (x+y) xs := by
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    unfold args
    rw [Fin.cases_zero,runAdd]
    rfl
  unfold tri region
  rw [runChoose,runInc,PR.eval,PR.eval,aux]
  let t := (scan (escaped r)).eval (cons (x+y) xs)
  have u : t ≠ 0 ↔ ∃ i, i < x+y ∧ test r a i ≠ 0 ∧ atIndex x i ≠ atIndex y i := by
    unfold t xs
    simp only [scan_ok,runEscaped]
  change (if t = 0 then 1 else 0) ≠ 0 ↔ _
  constructor
  · intro p i h
    apply Classical.byContradiction
    intro e
    have lt : i < x+y := by
      apply Classical.byContradiction
      intro g
      exact e ((finite (x:=x) (by omega)).trans (finite (x:=y) (by omega)).symm)
    rw [ite_eq_right (u.mpr ⟨i,lt,h,e⟩)] at p
    exact p rfl
  · intro h
    split
    · decide
    next g => obtain ⟨i,_,s,e⟩ := u.mp g; exact (e (h i s)).elim
def lead (r : PR 2) : PR 3 :=
  let i : PR 3 := .proj 0
  let y : PR 3 := .proj 1
  let x : PR 3 := .proj 2
  ltIf (two Coeff.read i y) (two Coeff.read i x) (three (region r) i y x) .zero

def earlier (r : PR 2) (y x : Nat) :=
  ∃ i, atIndex y i < atIndex x i ∧ agree r i y x

theorem runLead (r : PR 2) (i y x : Nat) :
    (lead r).eval (cons i (cons y (cons x Fin.elim0))) ≠ 0 ↔
    atIndex y i < atIndex x i ∧ agree r i y x := by
  unfold lead
  rw [runLt,runThree,runTwo,runTwo,runRead,runRead]
  change (if atIndex y i < atIndex x i then tri (region r) i y x else 0) ≠ 0 ↔ _
  split <;> simp_all [runRegion]
  omega

def liftOrder (r : PR 2) : PR 2 :=
  let y : PR 2 := .proj 0
  let x : PR 2 := .proj 1
  chooseZero (three (scan (lead r)) x y x) .zero (inc .zero)

theorem comparison (r : PR 2) (y x : Nat) :
    test (liftOrder r) y x ≠ 0 ↔ earlier r y x := by
  unfold test liftOrder
  rw [runChoose,runThree]
  let t := tri (scan (lead r)) x y x
  have e : t ≠ 0 ↔ earlier r y x := by
    unfold t tri earlier
    simp only [scan_ok,runLead]
    constructor
    · rintro ⟨i,_,l⟩; exact ⟨i,l⟩
    rintro ⟨i,l,q⟩
    have s : i < x := by
      apply Classical.byContradiction
      intro g
      rw [finite (Nat.le_of_not_lt g)] at l
      omega
    exact ⟨i,s,l,q⟩
  change (if t=0 then 0 else 1) ≠ 0 ↔ _
  rw [←e]
  split <;> simp_all

theorem bit (r : PR 2) (y x : Nat) :
    test (liftOrder r) y x = 0 ∨ test (liftOrder r) y x = 1 := by
  unfold test liftOrder
  rw [runChoose]
  split
  · exact .inl rfl
  · exact .inr rfl

def table (p : PR 2) : PR 3 := two p (.proj 0) (.proj 1)
def equalCoef : PR 3 := eqIf (two Coeff.read (.proj 0) (.proj 1)) (.proj 2) (inc .zero) .zero

theorem evalTable (p : PR 2) (i x t : Nat) : tri (table p) i x t = test p i x := by
  rw [tri,table,runTwo]; rfl
theorem evalCoeff (i x t : Nat) :
    tri equalCoef i x t ≠ 0 ↔ atIndex x i = t := by
  rw [tri,equalCoef,runEq,runTwo,runRead]
  change (if atIndex x i = t then 1 else 0) ≠ 0 ↔ _
  split <;> simp_all

end Code

end PALogic.Spec.PA.Unary.Fib
