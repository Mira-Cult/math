import L2Logic.BetaCRTFresh
import L2Logic.BetaCRTInverseOps

/-! Base case of the literal finite CRT induction. The zero solution
and unit product satisfy empty old rows and every future inverse. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem notLtSelf (t : Term) : D T Γ (.neg (.lt t t)) := by
  let p := L2.Form.lt t t
  let H:=under T Γ
  have implication : D T Γ (.imp p (.eq (.succ .zero) .zero)) := by
    apply introImp
    exact impossibleRemainder (z:=.zero) (eqSymm (lift (.ax (.pa3 t)))) (hyp (by simp [p]))
  exact H.mp (H.contrapos implication) (lift (.ax (.pa1 .zero)))

namespace CRTData

theorem baseState (F : CRTData) (ready : F.Ready) :
    D T Γ (F.stateEx .zero) := by
  have base : D T [] (F.stateEx .zero) := by
    apply stateIntro ready cleanZero (cleanNum 1) cleanZero
    constructor
    · let H:=under T []
      apply gen0
      · exact H.mp (H.ex_falso _ _) (lift (.ax (.ltZero (.var F.iName))))
      · simp
    · let H:=under T []
      apply gen0
      · exact H.mp (H.ex_falso _ _) (lift (.ax (.ltZero (.var F.iName))))
      · simp
    · apply gen0
      · apply introImp
        apply introImp
        let Δ := [L2.Form.neg (.lt (.var F.iName) .zero)]++[.lt (.var F.iName) (.succ F.n)]
        let c : Congruence T Δ (F.modulusAt (.var F.iName)) (.mul (.num 1) (.num 1)) (.num 1) :=
          Congruence.ofEq (Polynomial.oneMul (.num 1))
        exact inverseAtIntro ready (cleanNum 1) (indexSelf F) (cleanNum 1) c (by simp [c,Congruence.ofEq,Term.vars])
      · simp
  exact weaken base (by simp)

theorem baseInvariant (F : CRTData) (ready : F.Ready) : D T Γ (F.invariant .zero) := by
  apply introImp
  exact baseState F ready

#print axioms baseInvariant
end CRTData
end L2Logic.ACA0.Context
