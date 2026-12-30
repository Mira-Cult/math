import NativeOrdinaryComplementaryPower
namespace NativeOrdinaryPeriod
set_option maxHeartbeats 400000

theorem stairCodeOverflow {n a : Nat} (h:n<a) : stairCode n a=0 := by
  have ne:a≠0:=by omega
  have le:2^n≤2^(a-1):=Nat.pow_le_pow_right (by decide) (by omega)
  simp [stairCode,ne,compl,Nat.sub_eq_zero_of_le le]

theorem stairRangeAll (n a : Nat) : stairCode n a<2^n := by
  by_cases h:a≤n
  · exact stairCodeRange h
  · rw [stairCodeOverflow (by omega)]
    exact Nat.two_pow_pos _

theorem stairCodeHomAll (C : OrdinaryTables) (n a b : Nat) :
    C.T n (stairCode n a) (stairCode n b)=stairCode n (stairProduct a b) := by
  by_cases ha:a≤n
  · by_cases hb:b≤n
    · exact stairCodeHom C ha hb
    · rw [stairCodeOverflow (by omega : n<b),C.rightZero _ _ (stairRangeAll n a)]
      by_cases az:a=0
      · simp [stairProduct,az,stairCodeOverflow (by omega : n<b)]
      · have lt:¬b<a:=by omega
        simp [stairProduct,az,lt,stairCode]
  · rw [stairCodeOverflow (by omega : n<a),C.leftZero _ _ (stairRangeAll n b)]
    by_cases hb:b≤n
    · have lt:b<a:=by omega
      simp [stairProduct,lt]
    · rw [stairCodeOverflow (by omega : n<b)]
      unfold stairProduct
      split
      · rw [stairCodeOverflow (by omega : n<b)]
      · rfl

theorem stairCodeProject {m n a : Nat} (mn:m≤n) : stairCode n a%2^m=stairCode m a := by
  by_cases az:a=0
  · simp [az,stairCode]
  by_cases an:a≤n
  · by_cases am:a≤m
    · have h:0<2^(a-1):=Nat.two_pow_pos _
      have le:2^(a-1)≤2^m:=Nat.pow_le_pow_right (by decide) (by omega)
      unfold stairCode
      rw [ite_eq_right az,ite_eq_right az]
      unfold compl
      apply (Nat.mod_eq_sub_iff h le).mpr
      have lt:2^(a-1)≤2^n:=Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.sub_add_cancel lt]
      exact Nat.pow_dvd_pow _ mn
    · rw [stairCodeOverflow (by omega : m<a)]
      unfold stairCode
      rw [ite_eq_right az]
      exact Nat.mod_eq_zero_of_dvd (complDvd (by omega : m≤a-1) (by omega : a-1≤n))
  · rw [stairCodeOverflow (by omega : n<a),stairCodeOverflow (by omega : m<a),Nat.zero_mod]

def LimitRow := {f : Nat→Nat // (∀ n,f n<2^n) ∧ ∀ m n,m≤n→f m=f n%2^m}
def limitZero : LimitRow := ⟨fun _=>0,fun n=>Nat.two_pow_pos _,by intro _ _ h;simp⟩
def limitMul (C : OrdinaryTables) (a b : LimitRow) : LimitRow :=
  ⟨fun n=>C.T n (a.val n) (b.val n),fun n=>C.range n _ _ (a.property.1 n) (b.property.1 n),
    by intro m n e;rw [C.project m n e _ _ (a.property.1 n) (b.property.1 n),←a.property.2 m n e,←b.property.2 m n e]⟩

def limitStair (a : Nat) : LimitRow := ⟨fun n=>stairCode n a,fun n=>stairRangeAll n a,
  fun _m _n mn=> (stairCodeProject mn).symm⟩

theorem limitStairZero : limitStair 0=limitZero:=rfl
theorem limitStairHom (C : OrdinaryTables) (a b : Nat) :
    limitMul C (limitStair a) (limitStair b)=limitStair (stairProduct a b) := by
  apply Subtype.ext;funext n
  exact stairCodeHomAll C n a b
theorem limitStairInj : Function.Injective limitStair := by
  intro a b e
  let n:=max a b
  have eq:stairCode n a=stairCode n b:=congrArg (fun x : LimitRow=>x.val n) e
  exact stairCodeInj (Nat.le_max_left _ _) (Nat.le_max_right _ _) eq

#print axioms stairCodeProject
#print axioms stairCodeHomAll
#print axioms limitStairHom
#print axioms limitStairInj
end NativeOrdinaryPeriod
namespace NativeOrdinaryPeriod
def actualLimit (C : OrdinaryTables) : Coherent LimitRow where
  stop:=limitZero
  mul:=limitMul C
  coord n a:=a.val n
  table n x y:=C.T n (x%2^n) (y%2^n)
  range n a:=a.property.1 n
  atStop _:=rfl
  reduction m n h a:=a.property.2 m n h
  separates := by intro a b h;apply Subtype.ext;funext n;exact h n
  hom n a b:=by
    change C.T n (a.val n) (b.val n)=C.T n (a.val n%2^n) (b.val n%2^n)
    rw [Nat.mod_eq_of_lt (a.property.1 n),Nat.mod_eq_of_lt (b.property.1 n)]
  rightZero n x:= by simp [C.rightZero n _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
  successor n x j xb:= by
    have p:0<2^n:=Nat.two_pow_pos _
    simp only [Nat.mod_eq_of_lt xb,Nat.mod_mod]
    rw [Nat.mod_eq_of_lt (C.range n x _ xb (Nat.mod_lt _ p))]
    exact C.successor n x j xb
theorem limitOnlyIdempotent (C : OrdinaryTables) (x : LimitRow) (h : limitMul C x x=x) : x=limitZero := by
  apply Subtype.ext;funext n
  exact onlyIdempotent C n (x.val n) (x.property.1 n) (congrArg (fun a : LimitRow=>a.val n) h)
#print axioms actualLimit
#print axioms limitOnlyIdempotent
end NativeOrdinaryPeriod
