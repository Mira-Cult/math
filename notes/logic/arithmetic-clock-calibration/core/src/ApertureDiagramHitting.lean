import ApertureDiagramHub

/-! A wire hit either blocks or uses the authorized old payload. Positive hits at an empty binder depth are explicitly blocked. -/
namespace Aperture.Names.Mixed.Numerics.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

variable {M : Henkin 3} {U : NumTm → NumTm → Prop} {d z : Nat}
  {r c : Bool} {x k : NumTm}

theorem receive_pay (t : Board.Binary M U) (h : Closed (testAt M U) d)
    (v : Board.Hit (ops M U) (data M d) d z false c x k)
    (b : (c && z == 0) = false) :
    Pays (testAt M U) (receive d c (val M x) (val M k) (numeral _ z)) := by
  have f := v b
  simp only [Bool.false_eq_true,ite_false,ops,data,Board.wrap,val_raw,wrapped,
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
          · have q : colour a=c := by
              rw [colour,m]
              cases c <;> simp [Code.bit]
            have p := f (raw u) ⟨e,q,n,(val_raw _).symm⟩
            rw [val_raw] at p
            rw [pin_exact]
            exact pays_ret p
      · exact h.block
    · exact h.block

theorem hit_pay (t : Board.Binary M U) (h : Closed (testAt M U) d)
    (v : Board.Hit (ops M U) (data M d) d z r c x k) :
    Pays (testAt M U) (hitCode d c (val M x) (val M k) (numeral _ z) (bit _ r)) := by
  by_cases b : (c && z == 0) = false
  · rw [hitCode]
    have e (a : Q (model M)) :
        (if c then ifZero (numeral _ z) (numeral _ 1) a else a)=a := by
      cases c
      · rfl
      · simp only [Bool.true_and,beq_eq_false_iff_ne] at b
        rw [ite_eq_left rfl,ifZero,ite_eq_right (mt num_eq_zero.mp b)]
    rw [e]
    cases r
    · rw [bit_false,ifZero,ite_eq_left rfl]; exact receive_pay t h v b
    · have f := v b
      simp only [ite_true,ops,data,Board.wrap,val_raw,wrapped,←testVal t] at f
      rw [bit_true,ifZero,ite_eq_right (S_ne_zero _),send,pin_exact]
      exact pays_ret f
  · cases c
    · exact (b rfl).elim
    cases z
    · rw [hitCode,ite_eq_left rfl,ifZero,num_zero,ite_eq_left rfl]
      exact h.block
    · exact (b rfl).elim

end
end Aperture.Names.Mixed.Numerics.Machine
