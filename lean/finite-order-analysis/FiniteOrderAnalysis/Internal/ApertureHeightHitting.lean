import FiniteOrderAnalysis.Internal.ApertureHeightHub

/-! A wire hit either blocks or uses the authorized old payload. Positive hits at an empty binder depth are explicitly blocked. -/
namespace Aperture.Names.Mixed.Numerics.Colours.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {vmax : Nat}
variable {B : Base} {m n : Nat}

open scoped Classical
open Aperture.Names.Mixed.Numerics.Machine

variable {M : Henkin (vmax+3)} {U : NumTm → NumTm → Prop} {d z : Nat}
  {r : Bool} {c : Height.Hue vmax} {x k : NumTm}

theorem receive_pay (t : Height.Binary M U) (h : Closed (testAt M U) (vmax+1) d)
    (v : Height.Hit (ops M U) (data M d) d z false c x k)
    (b : (c.val != 0 && z == 0) = false) :
    Pays (testAt M U) (receive d (numeral _ c.val) (val M x) (val M k) (numeral _ z)) := by
  have f := v b
  simp only [Bool.false_eq_true,ite_false,ops,data,Height.wrap,val_raw,wrapped,
    val_skip_zero,←testVal t] at f
  let a := second (protect d (val M x))
  let u := second (tail a)
  simp only [receive,keepPayload,ifZero,ifEq]
  split
  · exact h.block
  next e =>
    split
    next m =>
      split
      next n =>
        split
        · exact h.block
        · split
          · exact h.block
          · have p := f (raw u) ⟨e,m,n,(val_raw _).symm⟩
            rw [val_raw] at p
            rw [pin_exact]
            exact pays_ret p
      · exact h.block
    · exact h.block

theorem hit_pay (t : Height.Binary M U) (h : Closed (testAt M U) (vmax+1) d)
    (v : Height.Hit (ops M U) (data M d) d z r c x k) :
    Pays (testAt M U) (hitCode d (numeral _ c.val) (val M x) (val M k) (numeral _ z) (bit _ r)) := by
  by_cases b : (c.val != 0 && z == 0) = false
  · rw [hitCode]
    have e (a : Q (model M)) :
        ifZero (numeral _ c.val) a (ifZero (numeral _ z) (numeral _ 1) a)=a := by
      by_cases q : c.val = 0
      · rw [q,ifZero,num_zero,ite_eq_left rfl]
      have nz : z≠0 := by intro v; simp [q,v] at b
      rw [ifZero,ite_eq_right (mt num_eq_zero.mp q),ifZero,ite_eq_right (mt num_eq_zero.mp nz)]
    rw [e]
    cases r
    · rw [bit_false,ifZero,ite_eq_left rfl]; exact receive_pay t h v b
    · have f := v b
      simp only [ite_true,ops,data,Height.wrap,val_raw,wrapped,←testVal t] at f
      rw [bit_true,ifZero,ite_eq_right (S_ne_zero _),send,pin_exact]
      exact pays_ret f
  · have nz : c.val ≠ 0 := by intro q; simp [q] at b
    have e : z=0 := by apply Classical.byContradiction; intro v; simp [v] at b
    rw [hitCode,ifZero,ite_eq_right (mt num_eq_zero.mp nz),ifZero,e,num_zero,ite_eq_left rfl]
    exact h.block

end
end Aperture.Names.Mixed.Numerics.Colours.Machine
