import ArithmeticCalculusL2.ScopedAt

/-! Search terms · read a scoped Stock atom | two sorts | extensional equality | inverse of rendering -/
set_option autoImplicit false
namespace ArithmeticCalculusL2.Scoped
open Z3Source
variable {n m k l r s u v j i : Nat} {x y z a b : N n} {X Y Z : Fin r} {A B C E : F n r}

def number : (w : NumTm) → w.wf [n,r] = true → {x : N n // x.raw = w}
  | .var i, h => ⟨.atN ⟨i,by simpa [NumTm.wf,Ctx.allows,Ctx.depth,SortTy.level] using h⟩,rfl⟩
  | .zero, _ => ⟨.zero,rfl⟩
  | .succ a, h => let x := number a h; ⟨.succ x.val,congrArg NumTm.succ x.property⟩
  | .add a b, h =>
    have v := (Bool.and_eq_true_iff.mp (by rw [NumTm.wf] at h; exact h))
    let x := number a v.1
    let y := number b v.2
    ⟨.add x.val y.val,together NumTm.add x.property y.property⟩
  | .mul a b, h =>
    have v := (Bool.and_eq_true_iff.mp (by rw [NumTm.wf] at h; exact h))
    let x := number a v.1
    let y := number b v.2
    ⟨.mul x.val y.val,together NumTm.mul x.property y.property⟩

def asNumber (t : Tm) (h : t.has [n,r] .nat = true) : {x : N n // Tm.num x.raw = t} := by
  cases t with
  | num a =>
    let q := number (n:=n) (r:=r) a (Bool.and_eq_true_iff.mp h).1
    exact ⟨q.val,congrArg Tm.num q.property⟩
  | setVar =>
    have w := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    contradiction

def asSet (t : Tm) (h : t.has [n,r] .real = true) : {X : Fin r // Tm.setVar .nat X.val = t} := by
  have w := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  cases t with
  | num => contradiction
  | setVar b i =>
    have e : b = .nat := SortTy.set.inj w
    subst b
    exact ⟨⟨i,by simpa [Tm.has,Tm.wf,Tm.ty,Ctx.allows,Ctx.depth,SortTy.level] using h⟩,rfl⟩

theorem noMore (t : SortTy) : Ctx.allows [n,r] (.set (.set t)) ≠ true := by
  simp [Ctx.allows,SortTy.level]

def readEq (d : SortTy) (x y : Tm) (h : (Fm.eq d x y).wf [n,r] = true) :
    {a : F n r // a.raw = .eq d x y} := by
  rw [Fm.wf,Bool.and_eq_true,Bool.and_eq_true] at h
  cases d with
  | nat =>
    let a := asNumber x h.1.2
    let b := asNumber y h.2
    exact ⟨.eq a.val b.val,together (Fm.eq .nat) a.property b.property⟩
  | set t =>
    cases t with
    | set q => exact (noMore q h.1.1).elim
    | nat =>
      let a := asSet x h.1.2
      let b := asSet y h.2
      exact ⟨.same a.val b.val,together (Fm.eq .real) a.property b.property⟩

def readMem (d : SortTy) (x y : Tm) (h : (Fm.mem d x y).wf [n,r] = true) :
    {a : F n r // a.raw = .mem d x y} := by
  rw [Fm.wf,Bool.and_eq_true,Bool.and_eq_true] at h
  cases d with
  | nat =>
    let a := asNumber x h.1.2
    let b := asSet y h.2
    exact ⟨.bit a.val b.val,together (Fm.mem .nat) a.property b.property⟩
  | set t => exact (noMore t h.1.1).elim

#print axioms readEq
#print axioms readMem

end ArithmeticCalculusL2.Scoped
