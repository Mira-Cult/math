import ArithmeticCalculusL2.ScopedRaw

/-! Search terms · actual Stock number lift | actual set lift | cutoff under arbitrary quantifiers -/
set_option autoImplicit false
namespace ArithmeticCalculusL2.Scoped
open Z3Source
variable {n m k l r s u v j i : Nat} {x y z a b : N n} {X Y Z : Fin r} {A B C E : F n r}

theorem together {α β γ : Type} {a a' : α} {b b' : β}
    (f : α → β → γ) (x : a = a') (y : b = b') : f a b = f a' b' := by
  rw [x,y]

def MoveN (h : Num n m) (k : Nat) :=
  ∀ i : Fin n, (h i).raw = (NumTm.var i.val).lift k

def MoveR (f : Sets r s) (k : Nat) :=
  ∀ i : Fin r, (f i).val = if k ≤ i.val then i.val+1 else i.val

theorem MoveN.out {h : Num n m} (p : MoveN h k) (x : N n) :
    (x.run h).raw = x.raw.lift k := by
  induction x with
  | atN i => exact p i
  | _ => simp only [N.run,N.raw,NumTm.lift, *]

theorem shift0 : MoveN (n:=n) shift 0 := by
  intro i
  rw [NumTm.lift,ite_eq_left (Nat.zero_le _)]
  rfl

theorem succ0 : MoveR (r:=r) Fin.succ 0 := by
  intro i
  rw [ite_eq_left (Nat.zero_le _)]
  rfl

theorem MoveN.bound {h : Num n m} (p : MoveN h k) : MoveN (up h) (k+1) := by
  intro i
  cases i using Fin.cases with
  | zero => simp [N.raw,NumTm.lift]
  | succ j =>
    rw [upSucc,N.num,shift0.out,p]
    simp only [NumTm.lift, Fin.val_succ,Nat.succ_le_succ_iff]
    split <;> simp [NumTm.lift]

theorem MoveR.bound {f : Sets r s} (p : MoveR f k) : MoveR (liftS f) (k+1) := by
  intro i
  cases i using Fin.cases with
  | zero => simp
  | succ j =>
    simp only [liftSucc,Fin.val_succ,p j,Nat.succ_le_succ_iff]
    split <;> rfl

theorem MoveN.form {h : Num n m} (p : MoveN h k) (A : F n r) :
    (A.run h id).raw = A.raw.lift .nat k := by
  induction A generalizing m k with
  | eq a b => exact together Fm.eqN (p.out a) (p.out b)
  | bit a i => exact congrArg (fun t => Fm.memN t i.val) (p.out a)
  | allN _ ih => exact congrArg (Fm.all .nat) (ih p.bound)
  | exN _ ih => exact congrArg (Fm.ex .nat) (ih p.bound)
  | allR _ ih => rw [F.run,liftId]; exact congrArg (Fm.all .real) (ih p)
  | exR _ ih => rw [F.run,liftId]; exact congrArg (Fm.ex .real) (ih p)
  | same | bot => rfl
  | neg a ih => exact congrArg Fm.neg (ih p)
  | imp a b ih jh => exact together Fm.imp (ih p) (jh p)
  | and a b ih jh => exact together Fm.and (ih p) (jh p)
  | or a b ih jh => exact together Fm.or (ih p) (jh p)

theorem MoveR.set {f : Sets r s} (p : MoveR f k) (i : Fin r) :
    Tm.setVar .nat (f i).val = (Tm.setVar .nat i.val).lift .real k := by
  rw [p]
  simp only [Tm.lift,SortTy.real,true_and]
  split <;> rfl

theorem MoveR.form {f : Sets r s} (p : MoveR f k) (A : F n r) :
    (A.run N.atN f).raw = A.raw.lift .real k := by
  induction A generalizing s k with
  | eq => simp only [F.run,F.raw,N.ident]; rfl
  | same i j => exact together (Fm.eq .real) (p.set i) (p.set j)
  | bit a i =>
    rw [F.run,N.ident]
    exact congrArg (Fm.mem .nat (.num a.raw)) (p.set i)
  | allN _ ih => rw [F.run,upId]; exact congrArg (Fm.all .nat) (ih p)
  | exN _ ih => rw [F.run,upId]; exact congrArg (Fm.ex .nat) (ih p)
  | allR _ ih => exact congrArg (Fm.all .real) (ih p.bound)
  | exR _ ih => exact congrArg (Fm.ex .real) (ih p.bound)
  | bot => rfl
  | neg a ih => exact congrArg Fm.neg (ih p)
  | imp a b ih jh => exact together Fm.imp (ih p) (jh p)
  | and a b ih jh => exact together Fm.and (ih p) (jh p)
  | or a b ih jh => exact together Fm.or (ih p) (jh p)

theorem F.rawNum (a : F n r) : a.num.raw = a.raw.lift .nat 0 := shift0.form _
theorem F.rawReal (a : F n r) : a.real.raw = a.raw.lift .real 0 := succ0.form _

#print axioms F.rawNum
#print axioms F.rawReal

end ArithmeticCalculusL2.Scoped
