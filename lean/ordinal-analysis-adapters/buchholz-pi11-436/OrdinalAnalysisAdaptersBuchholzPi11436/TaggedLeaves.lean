import OrdinalAnalysisAdaptersBuchholzPi11436.LogicLeaves
import L2Logic.ArithmeticContext

/-! Literal object proofs for the distinguished equality and order
tags in the finite-ID source ABI. -/
set_option autoImplicit false
namespace ParameterFreeReaders.ObjectID.Named
open L2Logic.L2 L2Logic.ACA0.Context
open Aperture.Bridge

variable {T : F→Prop} {Γ : List F}

theorem eqTagForward (other : PR 2) (t u : NTerm) :
    D T Γ (.imp (atomFormula other 0 [.zero,t,u]) (.eq t u)) := by
  rw [show (.zero : NTerm)=.num 0 from rfl,tagShape]
  let H:=under T Γ
  apply H.or_elim (H.and_right _ _)
  let Δ := Γ++[Form.and (.neg (.eq .zero .zero))
    (.or (.and (.eq .zero (.num 13)) (.lt t u))
      (.and (.neg (.eq .zero (.num 13))) (tagGraph other 0 t u)))]
  have a0 : D T Δ (Form.and (.neg (.eq .zero .zero))
    (.or (.and (.eq .zero (.num 13)) (.lt t u))
      (.and (.neg (.eq .zero (.num 13))) (tagGraph other 0 t u)))) := hyp (by simp [Δ])
  have h : D T Δ (.neg (.eq .zero .zero)) := mp ((under T Δ).and_left _ _) a0
  have a : D T Δ (.eq t u) := mp (mp ((under T Δ).ex_falso (.eq .zero .zero) (.eq t u)) h) (eqRefl _)
  exact introImp (Γ:=Γ) a

theorem eqTagBack (other : PR 2) (t u : NTerm) :
    D T Γ (.imp (.eq t u) (atomFormula other 0 [.zero,t,u])) := by
  rw [show (.zero : NTerm)=.num 0 from rfl,tagShape]
  apply introImp
  exact (under T (Γ++[.eq t u])).or_inl ((under T (Γ++[.eq t u])).and_intro
    (eqRefl .zero) (hyp (p:=.eq t u) (by simp)))

private theorem thirteenNeZero : D T Γ (.neg (.eq (.num 13) .zero)) :=
  lift (.ax (.pa1 (.num 12)))

theorem natTagForward (other : PR 2) (t u : NTerm) :
    D T Γ (.imp (atomFormula other 0 [.num 13,t,u]) (.lt t u)) := by
  rw [tagShape]
  let H:=under T Γ
  apply H.or_elim
  · let Δ := Γ++[Form.and (.eq (.num 13) .zero) (.eq t u)]
    have a0 : D T Δ (.and (.eq (.num 13) .zero) (.eq t u)) := hyp (by simp [Δ])
    have h : D T Δ (.eq (.num 13) .zero) := mp ((under T Δ).and_left _ _) a0
    have a : D T Δ (.lt t u) := mp (mp ((under T Δ).ex_falso _ _) thirteenNeZero) h
    exact introImp (Γ:=Γ) a
  · let Δ := Γ++[Form.and (.neg (.eq (.num 13) .zero))
      (.or (.and (.eq (.num 13) (.num 13)) (.lt t u))
        (.and (.neg (.eq (.num 13) (.num 13))) (tagGraph other 13 t u)))]
    have a0 : D T Δ (Form.and (.neg (.eq (.num 13) .zero))
      (.or (.and (.eq (.num 13) (.num 13)) (.lt t u))
        (.and (.neg (.eq (.num 13) (.num 13))) (tagGraph other 13 t u)))) := hyp (by simp [Δ])
    have h : D T Δ (.or (.and (.eq (.num 13) (.num 13)) (.lt t u))
        (.and (.neg (.eq (.num 13) (.num 13))) (tagGraph other 13 t u))) :=
      mp ((under T Δ).and_right _ _) a0
    have bad : D T Δ (.imp (.and (.neg (.eq (.num 13) (.num 13))) (tagGraph other 13 t u)) (.lt t u)) := by
      let E := Δ++[Form.and (.neg (.eq (.num 13) (.num 13))) (tagGraph other 13 t u)]
      have a0 : D T E (.and (.neg (.eq (.num 13) (.num 13))) (tagGraph other 13 t u)) := hyp (by simp [E])
      have hN : D T E (.neg (.eq (.num 13) (.num 13))) := mp ((under T E).and_left _ _) a0
      exact introImp (mp (mp ((under T E).ex_falso _ _) hN) (eqRefl _))
    exact introImp (mp ((under T Δ).or_elim ((under T Δ).and_right _ _) bad) h)

theorem natTagBack (other : PR 2) (t u : NTerm) :
    D T Γ (.imp (.lt t u) (atomFormula other 0 [.num 13,t,u])) := by
  rw [tagShape]
  apply introImp
  let Δ := Γ++[Form.lt t u]
  have h : D T Δ (.lt t u) := hyp (by simp [Δ])
  have a := (under T Δ).and_intro (eqRefl (.num 13)) h
  exact (under T Δ).or_inr ((under T Δ).and_intro thirteenNeZero ((under T Δ).or_inl a))

#print axioms eqTagForward
#print axioms eqTagBack
#print axioms natTagForward
#print axioms natTagBack
end ParameterFreeReaders.ObjectID.Named
