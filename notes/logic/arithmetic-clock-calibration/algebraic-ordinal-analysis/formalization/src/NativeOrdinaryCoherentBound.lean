import NativeOrdinaryPeriod
namespace NativeOrdinaryPeriod
set_option maxHeartbeats 500000
/-- All conventional finite Laver levels and their ordinary reduction maps.
    It suffices to assume the defining generator recurrence and exact
    coordinate laws. No LT, unbounded period theorem, or rank input. -/
structure Coherent (A : Type) where
  stop : A
  mul : A→A→A
  coord : Nat→A→Nat
  table : Nat→Nat→Nat→Nat
  range : ∀ n a,coord n a<2^n
  atStop : ∀ n,coord n stop=0
  reduction : ∀ m n,m≤n→∀ a,coord m a=coord n a%2^m
  separates : ∀ a b,(∀ n,coord n a=coord n b)→a=b
  hom : ∀ n a b,coord n (mul a b)=table n (coord n a) (coord n b)
  rightZero : ∀ n x,table n x 0=0
  successor : ∀ n x j,x<2^n →
    table n x ((j+1)%2^n)=table n (table n x (j%2^n)) ((x+1)%2^n)

def coordinateRow {A : Type} (C : Coherent A) (n : Nat) (a : A) : Row where
  f j := C.table n (C.coord n a) (j%2^n)
  next x := C.table n x ((C.coord n a+1)%2^n)
  zero := by simp [C.rightZero]
  succ j := C.successor n (C.coord n a) j (C.range n a)

theorem squareZeroRow {A : Type} (C : Coherent A) (a : A) (sq : C.mul a a=C.stop) (n : Nat) :
    ∃ j≤n,2^j∣C.coord n a ∧ ∀ k,(coordinateRow C n a).f k=(coordinateRow C n a).f (k%2^j) := by
  let R:=coordinateRow C n a
  have hN:R.f (2^n)=0:=by simp [R,coordinateRow,C.rightZero]
  have hx:R.f (C.coord n a)=0:=by
    change C.table n (C.coord n a) (C.coord n a%2^n)=0
    rw [Nat.mod_eq_of_lt (C.range n a),←C.hom,sq,C.atStop]
  obtain ⟨p,_,pd,px,period⟩:=squareZeroPeriod R (2^n) (C.coord n a) (Nat.two_pow_pos _) hN hx
  obtain ⟨j,jb,rfl⟩:=pow2Divisor _ p pd
  exact ⟨j,jb,px,period⟩

theorem nonzeroCoordinate {A : Type} (C : Coherent A) (a : A) (h : a≠C.stop) : ∃ m,C.coord m a≠0 := by
  apply Classical.byContradiction
  intro e
  apply h
  apply C.separates
  intro m
  rw [C.atStop]
  apply Classical.byContradiction
  intro q
  exact e ⟨m,q⟩

/-- A self-annihilating nonterminal coherent row is already determined
    by one finite projection of its argument. -/
theorem squareZeroRowFactor {A : Type} (C : Coherent A) (a : A) (sq : C.mul a a=C.stop)
    (m : Nat) (hm : C.coord m a≠0) (b c : A) (equal : C.coord m b=C.coord m c) :
    C.mul a b=C.mul a c := by
  apply C.separates
  intro n
  let N:=max m n
  have mN:m≤N:=Nat.le_max_left _ _
  have nN:n≤N:=Nat.le_max_right _ _
  obtain ⟨j,jN,jd,period⟩:=squareZeroRow C a sq N
  have jm:j≤m:=by
    by_cases h:m≤j
    · have d:2^m∣C.coord N a:=Nat.dvd_trans (Nat.pow_dvd_pow _ h) jd
      have zero:=Nat.mod_eq_zero_of_dvd d
      rw [C.reduction m N mN a,zero] at hm
      exact False.elim (hm rfl)
    · omega
  have modEq : C.coord N b%2^j=C.coord N c%2^j:=by
    have d : 2^j∣2^m:=Nat.pow_dvd_pow _ jm
    rw [C.reduction m N mN b,C.reduction m N mN c] at equal
    exact (Nat.mod_mod_of_dvd _ d).symm.trans ((congrArg (fun x=>x%2^j) equal).trans (Nat.mod_mod_of_dvd _ d))
  have e : C.coord N (C.mul a b)=C.coord N (C.mul a c):=by
    rw [C.hom,C.hom]
    have hb : (coordinateRow C N a).f (C.coord N b)=C.table N (C.coord N a) (C.coord N b):=by
      simp [coordinateRow,Nat.mod_eq_of_lt (C.range N b)]
    have hc : (coordinateRow C N a).f (C.coord N c)=C.table N (C.coord N a) (C.coord N c):=by
      simp [coordinateRow,Nat.mod_eq_of_lt (C.range N c)]
    rw [←hb,←hc,period (C.coord N b),period (C.coord N c),modEq]
  rw [C.reduction n N nN (C.mul a b),C.reduction n N nN (C.mul a c),e]

theorem noBoundedInjection : ∀ B : Nat,∀ f : Nat→Nat,(∀ i,f i<B)→¬Function.Injective f := by
  intro B
  induction B with
  | zero=>intro f h _;exact Nat.not_lt_zero _ (h 0)
  | succ B ih=>
    intro f h hf
    by_cases ex:∃ i,f i=B
    · obtain ⟨i,ei⟩:=ex
      let skip : Nat→Nat:=fun j=>if j<i then j else j+1
      have skipNe : ∀ j,skip j≠i:=by intro j;unfold skip;split <;> omega
      have skipInj:Function.Injective skip:=by
        intro j k e;unfold skip at e
        split at e <;> split at e <;> omega
      apply ih (fun j=>f (skip j)) _ (fun _ _ e=>skipInj (hf e))
      intro j
      have ne:f (skip j)≠B:=fun e=>skipNe j (hf (e.trans ei.symm))
      have lt:=h (skip j);omega
    · apply ih f _ hf
      intro j
      have ne:f j≠B:=fun e=>ex ⟨j,e⟩
      have lt:=h j;omega

theorem noInfiniteSquareZeroRow {A : Type} (C : Coherent A) (a : A) (ha : a≠C.stop)
    (sq : C.mul a a=C.stop) (f : Nat→A) : ¬Function.Injective (fun n=>C.mul a (f n)) := by
  intro inj
  obtain ⟨m,hm⟩:=nonzeroCoordinate C a ha
  apply noBoundedInjection (2^m) (fun n=>C.coord m (f n)) (fun n=>C.range m (f n))
  intro i j e
  exact inj (squareZeroRowFactor C a sq m hm (f i) (f j) e)

#print axioms squareZeroRowFactor
#print axioms noInfiniteSquareZeroRow
end NativeOrdinaryPeriod
