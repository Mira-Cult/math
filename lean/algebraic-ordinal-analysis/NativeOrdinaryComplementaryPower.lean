import NativeOrdinaryCoherentBound
namespace NativeOrdinaryPeriod
set_option maxHeartbeats 400000
/-- Exact conventional row generator recurrence and finite reductions.
    No asymptotic period assumption. -/
structure OrdinaryTables where
  T : Nat→Nat→Nat→Nat
  range : ∀ n x y,x<2^n→y<2^n→T n x y<2^n
  leftZero : ∀ n y,y<2^n→T n 0 y=y
  rightZero : ∀ n x,x<2^n→T n x 0=0
  successor : ∀ n x j,x<2^n→
    T n x ((j+1)%2^n)=T n (T n x (j%2^n)) ((x+1)%2^n)
  project : ∀ m n,m≤n→∀ x y,x<2^n→y<2^n→T n x y%2^m=T m (x%2^m) (y%2^m)

theorem succLabel (N x : Nat) (h : x<N) : (x+1)%N=0 ∨ x<(x+1)%N := by
  by_cases e:x+1=N
  · rw [e,Nat.mod_self];exact Or.inl rfl
  · rw [Nat.mod_eq_of_lt (by omega)];exact Or.inr (by omega)

/-- Standard strict row property directly from the recursion, without
    invoking period or critical-point theory. -/
theorem strictRow (C : OrdinaryTables) (n : Nat) :
    ∀ x,0<x→x<2^n→∀ j,C.T n x (j%2^n)=0∨x<C.T n x (j%2^n) := by
  have pos : 0<2^n:=Nat.two_pow_pos _
  have H : ∀ d x,0<x→x<2^n→2^n-x=d→∀ j,C.T n x (j%2^n)=0∨x<C.T n x (j%2^n) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih=>
      intro x xp xb eq j
      induction j with
      | zero=>exact Or.inl (by simp [C.rightZero n x xb])
      | succ j ij=>
        rw [C.successor n x j xb]
        rcases ij with y0|yl
        · rw [y0,C.leftZero n _ (Nat.mod_lt _ pos)]
          exact succLabel _ x xb
        · let y:=C.T n x (j%2^n)
          have yb:y<2^n:=C.range n x _ xb (Nat.mod_lt _ pos)
          have yx:x<y:=yl
          have hy:=ih (2^n-y) (by omega) y (by omega) yb rfl (x+1)
          exact hy.elim Or.inl (fun h=>Or.inr (Nat.lt_trans yx h))
  exact fun x xp xb=>H (2^n-x) x xp xb rfl

def compl (n i : Nat) := 2^n-2^i

theorem complDvd {n i j : Nat} (ji : j≤i) (in' : i≤n) : 2^j∣compl n i := by
  unfold compl
  exact Nat.dvd_sub (Nat.pow_dvd_pow _ (Nat.le_trans ji in')) (Nat.pow_dvd_pow _ ji)

theorem complPositive {n i : Nat} (h : i<n) : 0<compl n i := by
  unfold compl
  have e : 2^i<2^n:=Nat.pow_lt_pow_right (by decide) h
  omega

theorem complBelow {n i : Nat} : compl n i<2^n := by
  have hi:0<2^i:=Nat.two_pow_pos _
  have hn:0<2^n:=Nat.two_pow_pos _
  unfold compl;omega

theorem complOrdered {n i j : Nat} (ji : j<i) (in' : i<n) : compl n i<compl n j := by
  have a:2^j<2^i:=Nat.pow_lt_pow_right (by decide) ji
  have b:2^i<2^n:=Nat.pow_lt_pow_right (by decide) in'
  unfold compl;omega

theorem intervalMod {N p x z : Nat} (_hp : 0<p) (xeq : x+p=N) (div : p∣x) (lo : x≤z) (hi : z<N) :
    z%p=z-x := by
  have e:z=x+(z-x):=by omega
  calc
    z%p=(x+(z-x))%p:=congrArg (fun a=>a%p) e
    _=(z-x)%p:=by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd div,Nat.zero_add,Nat.mod_mod]
    _=z-x:=Nat.mod_eq_of_lt (by omega)

/-- Ordinary complementary powers close under actual ordinary
    multiplication. All finite widths, no extra rank-dependent operations. -/
theorem complAction (C : OrdinaryTables) {n i j : Nat} (hin : i<n) (hjn : j<n) :
    C.T n (compl n i) (compl n j)=if j<i then compl n j else 0 := by
  let x:=compl n i
  let y:=compl n j
  let z:=C.T n x y
  have xp:0<x:=complPositive hin
  have xb:x<2^n:=complBelow
  have yb:y<2^n:=complBelow
  have zb:z<2^n:=C.range n x y xb yb
  have d:2^i∣x:=complDvd (Nat.le_refl _) (by omega)
  have hmod : z%2^i=y%2^i:=by
    change C.T n x y%2^i=y%2^i
    rw [C.project i n (by omega) x y xb yb,Nat.mod_eq_zero_of_dvd d,C.leftZero i _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
  have zorder : z=0∨x<z:=by
    simpa only [Nat.mod_eq_of_lt yb] using strictRow C n x xp xb y
  have ip:0<2^i:=Nat.two_pow_pos _
  have xeq:x+2^i=2^n:=by
    have e:2^i≤2^n:=Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [x,compl];omega
  change z=if j<i then y else 0
  by_cases ji:j<i
  · rw [ite_eq_left ji]
    have xy:x<y:=complOrdered ji hin
    have ymod:=intervalMod ip xeq d (Nat.le_of_lt xy) yb
    rcases zorder with z0|xz
    · rw [z0,Nat.zero_mod,ymod] at hmod
      omega
    · have zmod:=intervalMod ip xeq d (Nat.le_of_lt xz) zb
      rw [ymod,zmod] at hmod
      omega
  · rw [ite_eq_right ji]
    have dy:2^i∣y:=complDvd (by omega) (by omega)
    rcases zorder with z0|xz
    · exact z0
    · rw [Nat.mod_eq_zero_of_dvd dy,intervalMod ip xeq d (Nat.le_of_lt xz) zb] at hmod
      omega

theorem onlyIdempotent (C : OrdinaryTables) (n x : Nat) (xb : x<2^n)
    (idem : C.T n x x=x) : x=0 := by
  apply Classical.byContradiction
  intro h
  have st:=strictRow C n x (Nat.pos_of_ne_zero h) xb x
  rw [Nat.mod_eq_of_lt xb,idem] at st
  exact st.elim h (fun k=>Nat.lt_irrefl _ k)

#print axioms strictRow
#print axioms complAction
#print axioms onlyIdempotent
end NativeOrdinaryPeriod
namespace NativeOrdinaryPeriod
def stairCode (n a : Nat) : Nat := if a=0 then 0 else compl n (a-1)
def stairProduct (a b : Nat) : Nat := if a=0∨b<a then b else 0

theorem stairCodeRange {n a : Nat} (_h : a≤n) : stairCode n a<2^n := by
  unfold stairCode
  split
  · exact Nat.two_pow_pos _
  · exact complBelow

theorem stairCodeZero {n a : Nat} (h : a≤n) : stairCode n a=0↔a=0 := by
  unfold stairCode
  by_cases e:a=0
  · simp [e]
  · rw [ite_eq_right e]
    have pos:=complPositive (n:=n) (i:=a-1) (by omega)
    exact ⟨fun hx=>False.elim (Nat.ne_of_gt pos hx),fun hx=>False.elim (e hx)⟩

theorem stairCodeInj {n a b : Nat} (ha:a≤n) (hb:b≤n) (eq:stairCode n a=stairCode n b) : a=b := by
  by_cases az:a=0
  · have bz: b=0:=(stairCodeZero hb).mp (eq.symm.trans ((stairCodeZero ha).mpr az))
    omega
  by_cases bz:b=0
  · have a0:a=0:=(stairCodeZero ha).mp (eq.trans ((stairCodeZero hb).mpr bz))
    exact False.elim (az a0)
  unfold stairCode at eq
  rw [ite_eq_right az,ite_eq_right bz] at eq
  by_cases ab:a<b
  · have lt:=complOrdered (n:=n) (i:=b-1) (j:=a-1) (by omega) (by omega)
    omega
  by_cases ba:b<a
  · have lt:=complOrdered (n:=n) (i:=a-1) (j:=b-1) (by omega) (by omega)
    omega
  omega

theorem stairCodeHom (C : OrdinaryTables) {n a b : Nat} (ha:a≤n) (hb:b≤n) :
    C.T n (stairCode n a) (stairCode n b)=stairCode n (stairProduct a b) := by
  by_cases az:a=0
  · rw [(stairCodeZero ha).mpr az,C.leftZero n _ (stairCodeRange hb),stairProduct]
    simp [az]
  by_cases bz:b=0
  · rw [(stairCodeZero hb).mpr bz,C.rightZero n _ (stairCodeRange ha),stairProduct]
    simp [bz,stairCode]
  unfold stairCode
  rw [ite_eq_right az,ite_eq_right bz,complAction C (by omega) (by omega)]
  unfold stairProduct
  by_cases e:b<a
  · have lt:b-1<a-1:=by omega
    simp [e,lt,bz]
  · have nlt:¬b-1<a-1:=by omega
    simp [e,nlt,az]

#print axioms stairCodeInj
#print axioms stairCodeHom
end NativeOrdinaryPeriod
