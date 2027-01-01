import ArithmeticCalculusL2.ScopedTerms

/-! Search terms · simultaneous instantiation | binder transport | capture-free composition in the proof builder -/
set_option autoImplicit false
namespace ArithmeticCalculusL2.Scoped
open Z3Source
variable {n m k l r s u v j i : Nat} {x y z a b : N n} {X Y Z : Fin r} {A B C E : F n r}

variable {h : Num n m} {g : Num m k} {f : Sets r s} {a' : Sets s u}

def thenN (h : Num n m) (g : Num m k) : Num n k := fun i => (h i).run g

@[simp] theorem N.ident (t : N n) : t.run atN = t := by
  induction t <;> simp only [run, *]

theorem N.chain (t : N n) (h : Num n m) (g : Num m k) :
    (t.run h).run g = t.run (thenN h g) := by
  induction t <;> simp only [run, *] <;> rfl

@[simp] theorem upZero (h : Num n m) : up h 0 = .atN 0 := rfl
@[simp] theorem upSucc (h : Num n m) (i : Fin n) : up h i.succ = (h i).num := rfl
@[simp] theorem liftZero (f : Sets r s) : liftS f 0 = 0 := rfl
@[simp] theorem liftSucc (f : Sets r s) (i : Fin r) : liftS f i.succ = (f i).succ := rfl

@[simp] theorem upId : up (n:=n) N.atN = N.atN := by
  funext i
  cases i using Fin.cases <;> rfl
@[simp] theorem liftId : liftS (r:=r) id = id := by
  funext i
  cases i using Fin.cases <;> rfl

theorem N.slip (t : N n) (g : Num n m) :
    t.num.run (up g) = (t.run g).num := by
  rw [num,num,chain,chain]
  rfl

theorem thenUp (h : Num n m) (g : Num m k) :
    thenN (up h) (up g) = up (thenN h g) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact N.slip (h i) g

theorem thenLift (f : Sets r s) (t : Sets s u) :
    (liftS t) ∘ (liftS f) = liftS (t ∘ f) := by
  funext i
  cases i using Fin.cases <;> rfl

@[simp] theorem F.ident (a : F n r) : a.run N.atN id = a := by
  induction a <;> simp only [run,N.ident,id_eq,upId,liftId, *]

theorem F.chain (a : F n r) (h : Num n m) (f : Sets r s) (g : Num m k) (t : Sets s u) :
    (a.run h f).run g t = a.run (thenN h g) (t ∘ f) := by
  induction a generalizing m s k u <;>
    simp only [run, *,N.chain,thenUp,thenLift,Function.comp_apply]

#print axioms F.chain

end ArithmeticCalculusL2.Scoped
