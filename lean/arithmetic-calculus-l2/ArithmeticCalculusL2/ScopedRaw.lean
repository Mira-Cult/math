import ArithmeticCalculusL2.ScopedMoves

/-! Search terms · original formula and context | preservation of arithmetic shape under simultaneous parameter maps -/
set_option autoImplicit false
namespace ArithmeticCalculusL2.Scoped
open Z3Source
variable {n m k l r s u v j i : Nat} {x y z a b : N n} {X Y Z : Fin r} {A B C E : F n r}

def N.raw : N n → NumTm
  | .atN i => .var i.val
  | .zero => .zero
  | .succ a => .succ a.raw
  | .add a b => .add a.raw b.raw
  | .mul a b => .mul a.raw b.raw

def F.raw : {n r : Nat} → F n r → Fm
  | _,_,.bot => .bot
  | _,_,.eq x y => Fm.eqN x.raw y.raw
  | _,_,.same X Y => .eq .real (.setVar .nat X.val) (.setVar .nat Y.val)
  | _,_,.bit x X => Fm.memN x.raw X.val
  | _,_,.neg a => .neg a.raw
  | _,_,.imp a b => .imp a.raw b.raw
  | _,_,.and a b => .and a.raw b.raw
  | _,_,.or a b => .or a.raw b.raw
  | _,_,.allN a => .all .nat a.raw
  | _,_,.allR a => .all .real a.raw
  | _,_,.exN a => .ex .nat a.raw
  | _,_,.exR a => .ex .real a.raw

theorem N.wf (x : N n) (r : Nat) : x.raw.wf [n,r] = true := by
  induction x with
  | atN i => exact Bool.and_eq_true_iff.mpr ⟨rfl,decide_eq_true i.isLt⟩
  | zero => rfl
  | succ _ h => exact h
  | add _ _ h g | mul _ _ h g => exact Bool.and_eq_true_iff.mpr ⟨h,g⟩

theorem N.has (x : N n) (r : Nat) : (Tm.num x.raw).has [n,r] .nat = true :=
  Bool.and_eq_true_iff.mpr ⟨x.wf r,rfl⟩

theorem setHas (X : Fin r) (n : Nat) : (Tm.setVar .nat X.val).has [n,r] .real = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,decide_eq_true X.isLt⟩,rfl⟩

theorem F.wf (a : F n r) : a.raw.wf [n,r] = true := by
  induction a with
  | bot => rfl
  | eq x y => exact Bool.and_eq_true_iff.mpr ⟨x.has _,y.has _⟩
  | same X Y => exact Bool.and_eq_true_iff.mpr ⟨setHas X _,setHas Y _⟩
  | bit x X => exact Bool.and_eq_true_iff.mpr ⟨x.has _,setHas X _⟩
  | neg _ i | allN _ i | allR _ i | exN _ i | exR _ i => exact i
  | imp _ _ h g | and _ _ h g | or _ _ h g => exact Bool.and_eq_true_iff.mpr ⟨h,g⟩

def F.flat (a : F n r) : Prop := arith a.raw = true

theorem F.flatRun (a : F n r) (h : Num n m) (u : Sets r s) :
    (a.run h u).flat ↔ a.flat := by
  unfold flat
  induction a generalizing m s <;> simp only [run,raw,arith,Fm.eqN,Fm.memN,Bool.and_eq_true, *]

#print axioms F.wf
#print axioms F.flatRun

end ArithmeticCalculusL2.Scoped
