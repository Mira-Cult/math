import Mathlib.SetTheory.Ordinal.Exponential
set_option autoImplicit false
namespace OrdinalAnalysisMathlib.ReadingSpectrum
open Ordinal

/-- The paper's ordinal argument uses only these closure operations on
attained provable order types. They are explicit input obligations for
an object theory: this structure does not silently assert the closures
for any particular arithmetic calculus. -/
structure AttainedTypes (attains : Ordinal.{0}→Prop) (alpha : Ordinal.{0}) where
  infinite : ∀ l, attains l → Ordinal.omega0≤l
  strict : ∀ l, attains l → l<alpha
  cofinal : ∀ a, a<alpha → ∃ l, attains l ∧ a<l
  cut : ∀ l, attains l → ∀ a, Ordinal.omega0≤a → a<l → attains a
  finiteSum : ∀ n : Nat, 0<n → attains (Ordinal.omega0*(n : Ordinal.{0}))
  omegaProduct : ∀ l, attains l → attains (Ordinal.omega0*l)
  recurrentProduct : ∀ l, attains l → attains ((Ordinal.omega0^Ordinal.omega0)*l)

noncomputable def B (l : Ordinal.{0}) : Ordinal.{0} := 1+l/Ordinal.omega0
noncomputable def U (l : Ordinal.{0}) : Ordinal.{0} := Ordinal.omega0+(l/Ordinal.omega0-1)

theorem beta_pos (l : Ordinal.{0}) (h : Ordinal.omega0≤l) : 0<l/Ordinal.omega0 := by
  have q : 1≤l/Ordinal.omega0 := (Ordinal.mul_le_iff_le_div Ordinal.omega0_ne_zero).mp
    (by simpa only [mul_one] using h)
  exact zero_lt_one.trans_le q

theorem lower_B (l : Ordinal.{0}) (h : Ordinal.omega0≤l) : 2≤B l := by
  have q := beta_pos l h
  have one : 1≤l/Ordinal.omega0 := by simpa only [Order.succ_eq_add_one,zero_add] using Order.succ_le_iff.mpr q
  simpa [B,one_add_one_eq_two] using add_le_add_right one (1 : Ordinal.{0})

theorem upper_B (l : Ordinal.{0}) (h : Ordinal.omega0≤l) : B l≤l := by
  have q := Ordinal.div_le_of_le_mul (a:=l) (b:=Ordinal.omega0) (c:=l)
    (by simpa only [one_mul] using mul_le_mul_left Ordinal.one_lt_omega0.le l)
  have hb : 1+l/Ordinal.omega0≤1+l := add_le_add_right q _
  simpa [Ordinal.one_add_of_omega0_le h,B] using hb

theorem lower_U (l : Ordinal.{0}) : Ordinal.omega0≤U l := le_self_add

theorem upper_U (l : Ordinal.{0}) (h : Ordinal.omega0≤l) : U l≤l := by
  let beta := l/Ordinal.omega0
  have pos := beta_pos l h
  have one : 1≤beta := by simpa only [Order.succ_eq_add_one,zero_add] using Order.succ_le_iff.mpr pos
  have eq : 1+(beta-1)=beta := Ordinal.add_sub_cancel_of_le one
  have low : beta-1≤Ordinal.omega0*(beta-1) := by
    simpa only [one_mul] using mul_le_mul_left Ordinal.one_lt_omega0.le (beta-1)
  calc
    U l≤Ordinal.omega0+Ordinal.omega0*(beta-1) := add_le_add_right low _
    _=Ordinal.omega0*(1+(beta-1)) := by rw [mul_add,mul_one]
    _=Ordinal.omega0*beta := congrArg _ eq
    _≤l := Ordinal.mul_div_le l Ordinal.omega0

theorem recurrent_costs (l : Ordinal.{0}) (h : Ordinal.omega0≤l)
    (fixed : Ordinal.omega0*l=l) : B l=l ∧ U l=l := by
  have q : l/Ordinal.omega0=l := by
    calc
      _=Ordinal.omega0*l/Ordinal.omega0 := congrArg (fun a => a/Ordinal.omega0) fixed.symm
      _=l := Ordinal.mul_div_cancel _ Ordinal.omega0_ne_zero
  have sub : l-1=l := Ordinal.sub_eq_of_add_eq (Ordinal.one_add_of_omega0_le h)
  have high : Ordinal.omega0*Ordinal.omega0≤l := by
    exact (mul_le_mul_right h _).trans fixed.le
  have omegaAdd : Ordinal.omega0+l=l := by
    let b := l/Ordinal.omega0
    let r := l%Ordinal.omega0
    have dec : Ordinal.omega0*b+r=l := Ordinal.div_add_mod _ _
    have binf := (Ordinal.mul_le_iff_le_div Ordinal.omega0_ne_zero).mp high
    calc
      Ordinal.omega0+l=Ordinal.omega0+(Ordinal.omega0*b+r) := by rw [dec]
      _=(Ordinal.omega0*1+Ordinal.omega0*b)+r := by rw [mul_one,add_assoc]
      _=Ordinal.omega0*(1+b)+r := by rw [mul_add]
      _=l := by rw [Ordinal.one_add_of_omega0_le binf,dec]
  exact ⟨by simp [B,q,Ordinal.one_add_of_omega0_le h],by simp [U,q,sub,omegaAdd]⟩

theorem allInfiniteTypes {attains : Ordinal.{0}→Prop} {alpha : Ordinal.{0}}
    (T : AttainedTypes attains alpha) (a : Ordinal.{0}) (lo : Ordinal.omega0≤a) (hi : a<alpha) :
    attains a := by
  obtain ⟨l,hl,gt⟩ := T.cofinal a hi
  exact T.cut l hl a lo gt

/-- Three equal ranks on a cofinal subfamily, and strict upper bounds
throughout the original family. -/
theorem cofinalCosts {attains : Ordinal.{0}→Prop} {alpha : Ordinal.{0}}
    (T : AttainedTypes attains alpha) :
    (∀ l, attains l → B l<alpha ∧ U l<alpha) ∧
    (∀ a, a<alpha → ∃ l, attains l ∧ a<l ∧ B l=l ∧ U l=l) := by
  constructor
  · intro l hl
    exact ⟨(upper_B l (T.infinite l hl)).trans_lt (T.strict l hl),
      (upper_U l (T.infinite l hl)).trans_lt (T.strict l hl)⟩
  · intro a ha
    obtain ⟨l,hl,gt⟩ := T.cofinal a ha
    let l' := (Ordinal.omega0^Ordinal.omega0)*l
    have att : attains l' := T.recurrentProduct l hl
    have fixed : Ordinal.omega0*l'=l' := by
      change Ordinal.omega0*((Ordinal.omega0^Ordinal.omega0)*l)=(Ordinal.omega0^Ordinal.omega0)*l
      rw [←mul_assoc,←Ordinal.opow_one_add,Ordinal.one_add_of_omega0_le le_rfl]
    have nonzero : 1≤Ordinal.omega0^Ordinal.omega0 :=
      by simpa only [Order.succ_eq_add_one,zero_add] using
        (Order.succ_le_iff.mpr (Ordinal.opow_pos Ordinal.omega0 Ordinal.omega0_pos))
    have le : l≤l' := by simpa only [one_mul] using mul_le_mul_left nonzero l
    exact ⟨l',att,gt.trans_le le,recurrent_costs l' (T.infinite l' att) fixed⟩

/-- All batch ranks in the exact interval are attained by choosing the
positive block quotient, then taking a finite sum or omega product. -/
theorem batchSpectrum {attains : Ordinal.{0}→Prop} {alpha : Ordinal.{0}}
    (T : AttainedTypes attains alpha) (b : Ordinal.{0}) :
    (∃ l, attains l ∧ B l=b) ↔ 2≤b ∧ b<alpha := by
  constructor
  · rintro ⟨l,hl,rfl⟩
    exact ⟨lower_B l (T.infinite l hl),(upper_B l (T.infinite l hl)).trans_lt (T.strict l hl)⟩
  · rintro ⟨lo,hi⟩
    let beta := b-1
    have eq : 1+beta=b := Ordinal.add_sub_cancel_of_le (one_le_two.trans lo)
    have pos : 0<beta := by
      by_contra! h
      have z : beta=0 := le_antisymm h zero_le
      have e : 1=b := by simpa [z] using eq
      rw [←e] at lo
      exact (not_le_of_gt (by exact_mod_cast (show (1 : Nat)<2 by decide) : (1 : Ordinal.{0})<2)) lo
    have att : attains (Ordinal.omega0*beta) := by
      by_cases fin : beta<Ordinal.omega0
      · obtain ⟨n,e⟩ := Ordinal.lt_omega0.mp fin
        rw [e]
        have np : 0<n := by rw [e] at pos; exact_mod_cast pos
        exact T.finiteSum n np
      · apply T.omegaProduct
        apply allInfiniteTypes T beta (le_of_not_gt fin)
        exact (Ordinal.sub_le_self _ _).trans_lt hi
    exact ⟨_,att,by simpa [B,Ordinal.mul_div_cancel _ Ordinal.omega0_ne_zero] using eq⟩

/-- All single-query ranks in the exact interval are attained; their
joint values with B are given by the shared gamma coordinate. -/
theorem singleSpectrum {attains : Ordinal.{0}→Prop} {alpha : Ordinal.{0}}
    (T : AttainedTypes attains alpha) (u : Ordinal.{0}) :
    (∃ l, attains l ∧ U l=u) ↔ Ordinal.omega0≤u ∧ u<alpha := by
  constructor
  · rintro ⟨l,hl,rfl⟩
    exact ⟨lower_U l,(upper_U l (T.infinite l hl)).trans_lt (T.strict l hl)⟩
  · rintro ⟨lo,hi⟩
    let gamma := u-Ordinal.omega0
    let b := (2 : Ordinal.{0})+gamma
    have eq : Ordinal.omega0+gamma=u := Ordinal.add_sub_cancel_of_le lo
    have b_le : b≤u := by
      rw [←eq]
      exact add_le_add_left (Ordinal.natCast_lt_omega0 2).le gamma
    obtain ⟨l,hl,hb⟩ := (batchSpectrum T b).mpr ⟨le_self_add,b_le.trans_lt hi⟩
    let beta := l/Ordinal.omega0
    have pos := beta_pos l (T.infinite l hl)
    have bEq : 1+beta=1+(1+gamma) := by
      change 1+beta=2+gamma at hb
      rw [←add_assoc,one_add_one_eq_two]
      exact hb
    have bshift : beta=1+gamma := add_left_cancel bEq
    have sub : beta-1=gamma := by rw [bshift,Ordinal.add_sub_cancel]
    exact ⟨l,hl,by change Ordinal.omega0+(beta-1)=u; rw [sub,eq]⟩

#print axioms cofinalCosts
#print axioms batchSpectrum
#print axioms singleSpectrum
end OrdinalAnalysisMathlib.ReadingSpectrum
