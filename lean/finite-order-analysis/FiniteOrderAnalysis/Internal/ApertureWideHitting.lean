import FiniteOrderAnalysis.Internal.ApertureWideHub

/-! A wire hit either blocks or uses the authorized old payload. Positive hits at an empty binder depth are explicitly blocked. -/
namespace Aperture.Names.Mixed.Numerics.Width.Machine
open Z3Source Z3Source.Diagram Bridge Formula
open Aperture.Names.Mixed.Numerics.Machine
  (ifZero ifEq ifLt sum diff ap_zero ap_eq ap_lt ap_pair ap_add ap_sub ap_inc ap_const
   ap_one ap_two ap_hd ap_tl ap_left ap_right ap_cons ap_entry)
open Aperture.Names.Mixed.Numerics.Colours.Machine
noncomputable section
variable {vmax : Nat} {B : Base}
open scoped Classical
open Aperture.Names.Mixed.Numerics.Colours (val model val_eq val_raw val_zero val_s colour)
open Aperture.Names.Mixed.Telescopic

variable {M : Henkin (vmax+4)} {U : NumTm → NumTm → Prop} {d z : NumTm}
  {r : Bool} {c : Height.Hue vmax} {x k : NumTm}

theorem receive_pay (t : Telescopic.Binary M U) (h : Closed (testAt M U) (vmax+1) (Colours.val M d))
    (v : Telescopic.Hit M (ops M U) (data M d) d z false c x k)
    (b : c.val = 0 ∨ ¬Equal M z .zero) :
    Pays (testAt M U) (receive (Colours.val M d) (numeral _ c.val) (Colours.val M x) (Colours.val M k) (Colours.val M z)) := by
  have f := v b
  simp only [Bool.false_eq_true,ite_false,ops,data,Telescopic.wrap,Telescopic.shiftNum,pinNum,Colours.val_raw,Colours.val_zero,wrapped,
    ←testVal t] at f
  let a := second (protect (Colours.val M d) (Colours.val M x))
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
          · have p := f (raw u) ⟨e,m,n,(Colours.val_raw _).symm⟩
            rw [Colours.val_raw] at p
            exact pays_ret p
      · exact h.block
    · exact h.block

theorem hit_pay (t : Telescopic.Binary M U) (h : Closed (testAt M U) (vmax+1) (Colours.val M d))
    (v : Telescopic.Hit M (ops M U) (data M d) d z r c x k) :
    Pays (testAt M U) (hitCode (Colours.val M d) (numeral _ c.val) (Colours.val M x) (Colours.val M k) (Colours.val M z) (bit _ r)) := by
  by_cases b : c.val = 0 ∨ ¬Equal M z .zero
  · rw [hitCode]
    have e (a : Q (Colours.model M)) :
        ifZero (numeral _ c.val) a (ifZero (Colours.val M z) (numeral _ 1) a)=a := by
      by_cases q : c.val = 0
      · rw [q,ifZero,num_zero,ite_eq_left rfl]
      have nz : Colours.val M z ≠ 0 := fun u => (b.resolve_left q) (Colours.val_eq.mp u)
      rw [ifZero,ite_eq_right (mt num_eq_zero.mp q),ifZero,ite_eq_right nz]
    rw [e]
    cases r
    · rw [bit_false,ifZero,ite_eq_left rfl]; exact receive_pay t h v b
    · have f := v b
      simp only [ite_true,ops,data,Telescopic.wrap,Telescopic.shiftNum,pinNum,Colours.val_raw,Colours.val_zero,wrapped,←testVal t] at f
      rw [bit_true,ifZero,ite_eq_right (S_ne_zero _),send]
      exact pays_ret f
  · have nz : c.val ≠ 0 := fun q => b (Or.inl q)
    have e : Colours.val M z = 0 := Colours.val_eq.mpr (Classical.byContradiction (fun v => b (Or.inr v)))
    rw [hitCode,ifZero,ite_eq_right (mt num_eq_zero.mp nz),ifZero,e,ite_eq_left rfl]
    exact h.block

end
end Aperture.Names.Mixed.Numerics.Width.Machine
