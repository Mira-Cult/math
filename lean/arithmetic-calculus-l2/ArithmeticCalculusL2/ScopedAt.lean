import ArithmeticCalculusL2.ScopedShift

/-! Search terms · Stock specialization | simultaneous substitutions | decreasing de Bruijn indices | scope under binders -/
set_option autoImplicit false
namespace ArithmeticCalculusL2.Scoped
open Z3Source
variable {n m k l r s u v j i : Nat} {x y z a b : N n} {X Y Z : Fin r} {A B C E : F n r}

def AtN (h : Num n m) (k : Nat) (b : NumTm) :=
  ∀ i : Fin n, (h i).raw = NumTm.subst k b (.var i.val)

def AtR (f : Sets r s) (k j : Nat) :=
  ∀ i : Fin r, (f i).val = if i.val=k then j else if k < i.val then i.val-1 else i.val

theorem AtN.out {h : Num n m} {w : NumTm} (p : AtN h k w) (x : N n) :
    (x.run h).raw = NumTm.subst k w x.raw := by
  induction x with
  | atN i => exact p i
  | _ => simp only [N.run,N.raw,NumTm.subst, *]

theorem put0 (x : N n) : AtN (put x) 0 x.raw := by
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp [N.raw,NumTm.subst]

theorem use0 (X : Fin r) : AtR (useSet X) 0 X.val := by
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp

theorem AtN.bound {h : Num n m} {w : NumTm} (p : AtN h k w) :
    AtN (up h) (k+1) (w.lift 0) := by
  intro i
  cases i using Fin.cases with
  | zero => simp [N.raw,NumTm.subst]
  | succ j =>
    rw [upSucc,N.num,shift0.out,p]
    simp only [NumTm.subst,Fin.val_succ,Nat.succ.injEq,Nat.succ_lt_succ_iff]
    split
    · rfl
    · split
      · simp [NumTm.lift]
        omega
      · simp [NumTm.lift]

theorem AtR.bound {f : Sets r s} (p : AtR f k j) : AtR (liftS f) (k+1) (j+1) := by
  intro i
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    simp only [liftSucc,Fin.val_succ,p i,Nat.succ.injEq,Nat.succ_lt_succ_iff]
    split <;> first | rfl | (split <;> omega)

theorem AtN.form {h : Num n m} {w : NumTm} (p : AtN h k w) (A : F n r) :
    (A.run h id).raw = A.raw.subst .nat k (.num w) := by
  induction A generalizing m k w with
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

theorem AtR.set {f : Sets r s} (p : AtR f k j) (X : Fin r) :
    Tm.setVar .nat (f X).val = Tm.subst .real k (.setVar .nat j) (.setVar .nat X.val) := by
  rw [p]
  simp only [Tm.subst,SortTy.real,↓reduceIte]
  split <;> first | rfl | (split <;> rfl)

theorem AtR.form {f : Sets r s} (p : AtR f k j) (A : F n r) :
    (A.run N.atN f).raw = A.raw.subst .real k (.setVar .nat j) := by
  induction A generalizing s k j with
  | eq => simp only [F.run,F.raw,N.ident]; rfl
  | same X Y => exact together (Fm.eq .real) (p.set X) (p.set Y)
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

theorem F.rawSub (a : F (n+1) r) (x : N n) :
    (a.sub x).raw = a.raw.subst .nat 0 (.num x.raw) := (put0 x).form _
theorem F.rawSel (a : F n (r+1)) (X : Fin r) :
    (a.sel X).raw = a.raw.subst .real 0 (.setVar .nat X.val) := (use0 X).form _

#print axioms F.rawSub
#print axioms F.rawSel

end ArithmeticCalculusL2.Scoped
