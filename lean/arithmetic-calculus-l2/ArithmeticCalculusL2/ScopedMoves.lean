import ArithmeticCalculusL2.ScopedCompose

/-! Search terms · map a parameter under a number or set binder | variable substitution | naturality of instantiation -/
set_option autoImplicit false
namespace ArithmeticCalculusL2.Scoped
open Z3Source
variable {n m k l r s u v j i : Nat} {x y z a b : N n} {X Y Z : Fin r} {A B C E : F n r}

@[simp] theorem putZero (x : N n) : put x 0 = x := rfl
@[simp] theorem putSucc (x : N n) (i : Fin n) : put x i.succ = .atN i := rfl
@[simp] theorem useZero (X : Fin r) : useSet X 0 = X := rfl
@[simp] theorem useSucc (X : Fin r) (i : Fin r) : useSet X i.succ = i := rfl

@[simp] theorem thenId (h : Num n m) : thenN h N.atN = h := funext fun i => N.ident (h i)
@[simp] theorem idThen (h : Num n m) : thenN N.atN h = h := rfl

@[simp] theorem N.drop (x y : N n) : x.num.run (put y) = x := by
  rw [num,chain]
  exact x.ident

theorem thenPut (x : N n) (h : Num n m) :
    thenN (put x) h = thenN (up h) (put (x.run h)) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact (N.drop (h j) _).symm

theorem thenUse (X : Fin r) (f : Sets r s) :
    f ∘ useSet X = useSet (f X) ∘ liftS f := by
  funext i
  cases i using Fin.cases <;> rfl

theorem F.natur (A : F n r) (h : Num n m) (f : Sets r s) :
    A.num.run (up h) f = (A.run h f).num := by
  rw [num,num,chain,chain]
  rfl

theorem F.reals (A : F n r) (h : Num n m) (f : Sets r s) :
    A.real.run h (liftS f) = (A.run h f).real := by
  simp only [real,chain,idThen,thenId]
  rfl

theorem F.specialize (A : F (n+1) r) (x : N n) (h : Num n m) (f : Sets r s) :
    (A.sub x).run h f = (A.run (up h) f).sub (x.run h) := by
  rw [sub,sub,chain,chain,thenPut]
  rfl

theorem F.replace (A : F n (r+1)) (X : Fin r) (h : Num n m) (f : Sets r s) :
    (A.sel X).run h f = (A.run h (liftS f)).sel (f X) := by
  simp only [sel,chain,idThen,thenId,thenUse]

@[simp] theorem F.drop (A : F n r) (x : N n) : A.num.sub x = A := by
  rw [num,sub,chain]
  exact A.ident

@[simp] theorem F.erase (A : F n r) (X : Fin r) : A.real.sel X = A := by
  rw [real,sel,chain,idThen]
  exact A.ident

theorem F.square (A : F n r) : A.num.real = A.real.num := by
  simpa only [upId] using A.natur N.atN Fin.succ

#print axioms F.specialize
#print axioms F.replace

end ArithmeticCalculusL2.Scoped
