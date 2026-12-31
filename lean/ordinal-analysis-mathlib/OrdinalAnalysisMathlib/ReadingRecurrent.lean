import Mathlib.SetTheory.Ordinal.Exponential
set_option autoImplicit false
namespace OrdinalAnalysisMathlib.ReadingRecurrent
open Ordinal

theorem omega_le_mul (a : Ordinal) (h : 0<a) : Ordinal.omega0≤Ordinal.omega0*a := by
  have one : 1≤a := by simpa only [Order.succ_eq_add_one,zero_add] using Order.succ_le_iff.mpr h
  simpa only [mul_one] using mul_le_mul_right one Ordinal.omega0

theorem le_omega_mul (a : Ordinal) : a≤Ordinal.omega0*a := by
  simpa only [one_mul] using mul_le_mul_left (Ordinal.one_lt_omega0.le) a

theorem batchRecurrent (lambda : Ordinal) (hinf : Ordinal.omega0≤lambda) :
    1+lambda/Ordinal.omega0=lambda ↔ Ordinal.omega0*lambda=lambda := by
  constructor
  · intro e
    let beta := lambda/Ordinal.omega0
    have binf : Ordinal.omega0≤beta := by
      by_contra! h
      obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp h
      have bad : lambda<Ordinal.omega0 := by
        rw [←e,show lambda/Ordinal.omega0=beta from rfl,hn,←Nat.cast_add_one_comm,←Nat.cast_succ]
        exact Ordinal.natCast_lt_omega0 (n+1)
      exact (not_lt_of_ge hinf) bad
    have eq : beta=lambda := by
      rw [←e]
      exact (Ordinal.one_add_of_omega0_le binf).symm
    have h : Ordinal.omega0*lambda≤lambda := by
      calc
        Ordinal.omega0*lambda=Ordinal.omega0*beta := congrArg _ eq.symm
        _≤lambda := Ordinal.mul_div_le lambda Ordinal.omega0
    exact le_antisymm h (le_omega_mul lambda)
  · intro h
    have q : lambda/Ordinal.omega0=lambda := by
      calc
        lambda/Ordinal.omega0=Ordinal.omega0*lambda/Ordinal.omega0 := congrArg (fun a => a/Ordinal.omega0) h.symm
        _=lambda := Ordinal.mul_div_cancel lambda Ordinal.omega0_ne_zero
    rw [q,Ordinal.one_add_of_omega0_le hinf]

theorem omega_add_infinite (a : Ordinal)
    (h : Ordinal.omega0*Ordinal.omega0≤a) :
    Ordinal.omega0+a=a := by
  let q := a/Ordinal.omega0
  let r := a%Ordinal.omega0
  have decomp : Ordinal.omega0*q+r=a := Ordinal.div_add_mod a Ordinal.omega0
  have high : Ordinal.omega0≤q :=
    (Ordinal.mul_le_iff_le_div Ordinal.omega0_ne_zero).mp h
  calc
    Ordinal.omega0+a=Ordinal.omega0+(Ordinal.omega0*q+r) := by rw [decomp]
    _ = (Ordinal.omega0*1+Ordinal.omega0*q)+r := by rw [mul_one,add_assoc]
    _ = Ordinal.omega0*(1+q)+r := by rw [mul_add]
    _ = a := by rw [Ordinal.one_add_of_omega0_le high,decomp]

theorem omega_add_small (a : Ordinal)
    (h : a<Ordinal.omega0*Ordinal.omega0) :
    Ordinal.omega0+a<Ordinal.omega0*Ordinal.omega0 := by
  let q := a/Ordinal.omega0
  let r := a%Ordinal.omega0
  have decomp : Ordinal.omega0*q+r=a := Ordinal.div_add_mod a Ordinal.omega0
  have small : q<Ordinal.omega0 :=
    (Ordinal.lt_mul_iff_div_lt Ordinal.omega0_ne_zero).mp h
  obtain ⟨n,eq⟩ := Ordinal.lt_omega0.mp small
  have step : Ordinal.omega0*(1+q)+r<Ordinal.omega0*(1+q)+Ordinal.omega0 :=
    add_lt_add_right (Ordinal.mod_lt a Ordinal.omega0_ne_zero) _
  have bound : Ordinal.omega0*(1+q)+Ordinal.omega0<Ordinal.omega0*Ordinal.omega0 := by
    rw [←Ordinal.mul_succ]
    apply mul_lt_mul_of_pos_left _ Ordinal.omega0_pos
    rw [eq,←Nat.cast_add_one_comm,←Nat.cast_succ,Order.succ_eq_add_one,←Nat.cast_succ]
    exact Ordinal.natCast_lt_omega0 (n+2)
  have eq' : Ordinal.omega0+a=Ordinal.omega0*(1+q)+r := by
    rw [←decomp,mul_add,mul_one,add_assoc]
  exact eq' ▸ step.trans bound

/-- Classification of exact chronological equality with single-query
optimum at every infinite order type. -/
theorem singleRecurrent (lambda : Ordinal) (hinf : Ordinal.omega0≤lambda) :
    Ordinal.omega0+(lambda/Ordinal.omega0-1)=lambda ↔
      lambda=Ordinal.omega0 ∨ Ordinal.omega0*lambda=lambda := by
  let beta := lambda/Ordinal.omega0
  have bpos : 0<beta := by
    have h : 1≤beta :=
      (Ordinal.mul_le_iff_le_div Ordinal.omega0_ne_zero).mp (by simpa using hinf)
    exact lt_of_lt_of_le zero_lt_one h
  constructor
  · intro h
    change Ordinal.omega0+(beta-1)=lambda at h
    by_cases bfin : beta<Ordinal.omega0
    · obtain ⟨n,eq⟩ := Ordinal.lt_omega0.mp bfin
      have npos : 0<n := by rw [eq] at bpos; exact_mod_cast bpos
      cases n with
      | zero => omega
      | succ n =>
        have betaEq : beta=1+(n : Ordinal) := by rw [eq,Nat.cast_succ,Nat.cast_add_one_comm]
        have sub : beta-1=(n : Ordinal) := by rw [betaEq,Ordinal.add_sub_cancel]
        rw [sub] at h
        by_cases nzero : n=0
        · left
          simpa [nzero] using h.symm
        · have ge : 2≤beta := by rw [eq]; exact_mod_cast (show 2≤n+1 from by omega)
          have lamGe : Ordinal.omega0*2≤lambda :=
            (mul_le_mul_right ge Ordinal.omega0).trans (Ordinal.mul_div_le lambda Ordinal.omega0)
          have lamLt : lambda<Ordinal.omega0*2 := by
            rw [←h,show (2 : Ordinal)=Order.succ 1 by simp [Order.succ_eq_add_one,one_add_one_eq_two],
              Ordinal.mul_succ,mul_one]
            exact add_lt_add_right (Ordinal.natCast_lt_omega0 n) _
          exact False.elim ((not_lt_of_ge lamGe) lamLt)
    · have binf : Ordinal.omega0≤beta := le_of_not_gt bfin
      have sub : beta-1=beta := Ordinal.sub_eq_of_add_eq (Ordinal.one_add_of_omega0_le binf)
      rw [sub] at h
      by_cases small : beta<Ordinal.omega0*Ordinal.omega0
      · have lamGt : Ordinal.omega0*Ordinal.omega0≤lambda :=
          (mul_le_mul_right binf Ordinal.omega0).trans (Ordinal.mul_div_le lambda Ordinal.omega0)
        exact False.elim ((not_lt_of_ge lamGt) (h ▸ omega_add_small beta small))
      · have eq : beta=lambda := (omega_add_infinite beta (le_of_not_gt small)).symm.trans h
        right
        exact le_antisymm (calc
          Ordinal.omega0*lambda=Ordinal.omega0*beta := congrArg _ eq.symm
          _≤lambda := Ordinal.mul_div_le lambda Ordinal.omega0) (le_omega_mul lambda)
  · rintro (e|e)
    · have q : Ordinal.omega0/Ordinal.omega0=1 := by
        calc
          _=Ordinal.omega0*1/Ordinal.omega0 := by rw [mul_one]
          _=1 := Ordinal.mul_div_cancel 1 Ordinal.omega0_ne_zero
      rw [e,q,Ordinal.sub_self,add_zero]
    · have q : lambda/Ordinal.omega0=lambda := by
        calc
          _=Ordinal.omega0*lambda/Ordinal.omega0 := congrArg (fun a => a/Ordinal.omega0) e.symm
          _=lambda := Ordinal.mul_div_cancel lambda Ordinal.omega0_ne_zero
      have sub : lambda-1=lambda := Ordinal.sub_eq_of_add_eq (Ordinal.one_add_of_omega0_le hinf)
      have high : Ordinal.omega0*Ordinal.omega0≤lambda := by
        calc
          _≤Ordinal.omega0*lambda := mul_le_mul_right hinf _
          _=lambda := e
      rw [q,sub,omega_add_infinite lambda high]

theorem omega_mul_omegaPowOmega :
    Ordinal.omega0 * (Ordinal.omega0 ^ Ordinal.omega0 : Ordinal) =
      Ordinal.omega0 ^ Ordinal.omega0 := by
  rw [←Ordinal.opow_one_add,Ordinal.one_add_of_omega0_le le_rfl]

theorem fixed_nonzero_large (a : Ordinal) (pos : 0<a)
    (fixed : Ordinal.omega0*a=a) :
    Ordinal.omega0 ^ Ordinal.omega0≤a := by
  have pow : ∀ n : Nat, Ordinal.omega0^n≤a := by
    intro n
    induction n with
    | zero => simpa only [pow_zero,Order.succ_eq_add_one,zero_add] using Order.succ_le_iff.mpr pos
    | succ n ih =>
      rw [pow_succ']
      exact (mul_le_mul_right ih _).trans fixed.le
  apply (Ordinal.opow_le_of_isSuccLimit Ordinal.omega0_ne_zero Ordinal.isSuccLimit_omega0).mpr
  intro b hb
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp hb
  simpa only [Ordinal.opow_natCast] using pow n

/-- Exact positive fixed points of left multiplication by omega. -/
theorem fixedMulOmegaIff (lambda : Ordinal) (pos : 0<lambda) :
    Ordinal.omega0*lambda=lambda ↔
      ∃ z : Ordinal, 0<z ∧ lambda=(Ordinal.omega0^Ordinal.omega0)*z := by
  let kappa := (Ordinal.omega0^Ordinal.omega0 : Ordinal)
  have kpos : 0<kappa := Ordinal.opow_pos _ Ordinal.omega0_pos
  constructor
  · intro fixed
    let q := lambda/kappa
    let r := lambda%kappa
    have dec : kappa*q+r=lambda := Ordinal.div_add_mod lambda kappa
    have calcEq : kappa*q+Ordinal.omega0*r=kappa*q+r := by
      calc
        _=Ordinal.omega0*(kappa*q+r) := by
          rw [mul_add,←mul_assoc,show Ordinal.omega0*kappa=kappa from omega_mul_omegaPowOmega]
        _=lambda := by rw [dec,fixed]
        _=_ := dec.symm
    have fr := add_left_cancel calcEq
    have rr : r=0 := by
      by_contra h
      have large := fixed_nonzero_large r (lt_of_le_of_ne zero_le (Ne.symm h)) fr
      exact (not_lt_of_ge large) (Ordinal.mod_lt lambda kpos.ne')
    have pure : lambda=kappa*q := by simpa only [rr,add_zero] using dec.symm
    refine ⟨q,?_ ,pure⟩
    by_contra! h
    have qzero : q=0 := le_antisymm h zero_le
    rw [qzero,mul_zero] at pure
    exact pos.ne' pure
  · rintro ⟨q,_,rfl⟩
    rw [←mul_assoc,omega_mul_omegaPowOmega]

theorem batchRecurrentPow (lambda : Ordinal) (hinf : Ordinal.omega0≤lambda) :
    1+lambda/Ordinal.omega0=lambda ↔
    ∃ z : Ordinal, 0<z ∧ lambda=(Ordinal.omega0^Ordinal.omega0)*z :=
  (batchRecurrent lambda hinf).trans (fixedMulOmegaIff lambda (Ordinal.omega0_pos.trans_le hinf))

#print axioms batchRecurrentPow
#print axioms fixedMulOmegaIff
#print axioms batchRecurrent
#print axioms singleRecurrent
end OrdinalAnalysisMathlib.ReadingRecurrent
