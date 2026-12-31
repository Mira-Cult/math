import OrdinalAnalysisAdaptersBuchholzPi11Proof436.TagGraphDerives
import OrdinalAnalysisAdaptersBuchholzPRA436.GeneratorPRA
import L2Logic.PRGraphAddition
import L2Logic.ArithmeticDifference
import PRALogic.Completeness

/-! Literal comparison of the actual tag-13 source PR predicate with
the ordinary PA strict order. Use arbitrary-model PRA arithmetic to
produce actual QF derivations, the checked PRA-to-PA transfer, and
object PA additive difference elimination. -/
set_option autoImplicit false
set_option warningAsError true
namespace ParameterFreeReaders.ObjectID.Named
open ParameterFreeReaders.ObjectID.PRAModel
open ParameterFreeReaders.ObjectID
open L2Logic.ACA0.Context
open L2Logic.L2
open Aperture.Bridge Aperture.Code
open Aperture.PRA (push)
open Aperture.PRA.Object (Tm Fm)
open LogicCommon.Hilbert

def tag13Vars : Fm := tagFm 13 [.var 0,.var 1]
def plusTm (a b : Tm) : Tm := .two plus b a
def gapTm : Tm := .two minus (.succ (.var 0)) (.var 1)
def gapEquation : Fm := .eq (plusTm (.succ (.var 0)) gapTm) (.var 1)
def witnessEquation : Fm := .eq (plusTm (.succ (.var 0)) (.var 2)) (.var 1)

namespace Source
open Aperture.PRA Aperture.PRA.Object Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed

theorem tag13Forward : Aperture.PRA.Object.Derives plain [] (.imp tag13Vars gapEquation) := by
  apply Aperture.PRA.Object.complete
  intro M _ _ _ ν _ h
  have lt : ν 0<ₚν 1 := by
    apply (natLTTagModel (ν 0) (ν 1)).mp
    simpa [tag13Vars,tagFm,Fm.holds,tagTmVal,packTmCons,packTmNil,litTmVal,Tm.valSucc,Tm.valZero,Tm.val,O] using h
  change (plusTm (.succ (.var 0)) gapTm).val ν=ν 1
  simp only [plusTm,gapTm,Tm.valTwo,Tm.valSucc,Tm.val]
  exact invSub (S (ν 0)) (ν 1) lt

theorem tag13Backward : Aperture.PRA.Object.Derives plain [] (.imp witnessEquation tag13Vars) := by
  apply Aperture.PRA.Object.complete
  intro M _ _ _ ν _ h
  have eq : S (ν 0) ⊕ₚ ν 2=ν 1 := by
    simpa [witnessEquation,plusTm,Fm.holds,Tm.valTwo,Tm.valSucc,Tm.val,plusM] using h
  have lt : ν 0<ₚν 1 := by
    unfold LTh
    rw [← eq]
    exact leParts _ _
  have tag:=(natLTTagModel (ν 0) (ν 1)).mpr lt
  simpa [tag13Vars,tagFm,Fm.holds,tagTmVal,packTmCons,packTmNil,litTmVal,Tm.valSucc,Tm.valZero,Tm.val,O] using tag

end Source
variable {T : F→Prop} {Γ : List F}

theorem tag13VarsGraph (ρ : Nat→NTerm) :
    D T Γ (L2Logic.ACA0.Context.translate ρ tag13Vars) ↔ D T Γ (.lt (ρ 0) (ρ 1)) := by
  constructor
  · intro d
    have imp : D T [] (.imp (L2Logic.ACA0.Context.translate ρ tag13Vars) (L2Logic.ACA0.Context.translate ρ gapEquation)) := praLiteralTransfer Source.tag13Forward ρ
    have sum : D T Γ (L2Logic.ACA0.Context.translate ρ gapEquation):=
      mp (weaken imp (by simp)) d
    apply withTermValue gapTm ρ _ []
    intro y _ dy
    let Δ:=Γ++[termGraph gapTm ρ (.var y)]
    have ext : ∀ q∈Γ,q∈Δ:=fun q h=>List.mem_append_left _ h
    have t0 : D T Δ (termGraph (.var 0) ρ (ρ 0)):=(termVar 0 ρ (ρ 0) Δ).mpr (eqRefl _)
    have t1 : D T Δ (termGraph (.var 1) ρ (ρ 1)):=(termVar 1 ρ (ρ 1) Δ).mpr (eqRefl _)
    have ts :=termSuccGraph ρ (.var 0) (ρ 0) t0
    have addVal : D T Δ (termGraph (plusTm (.succ (.var 0)) gapTm) ρ (.add (.succ (ρ 0)) (.var y))) :=
      termOpIntro plus (push gapTm (push (.succ (.var 0)) Fin.elim0)) ρ
        (push (.var y) (push (.succ (ρ 0)) Fin.elim0)) _ (fun i=>Fin.cases dy (fun j=>Fin.cases ts (fun z=>Fin.elim0 z) j) i)
        (weaken (graphPlus (T:=T) (.succ (ρ 0)) (.var y)) (by simp))
    have eq := eqElim (plusTm (.succ (.var 0)) gapTm) (.var 1) ρ
      (.add (.succ (ρ 0)) (.var y)) (ρ 1) (weaken sum ext) addVal t1
    have eq' : D T Δ (.eq (.succ (.add (ρ 0) (.var y))) (ρ 1)) :=
      eqTrans (eqSymm (liftPA (PALogic.PAControls.succ_add (ρ 0) (.var y)))) eq
    exact mp (ltRwRight (ρ 0) eq') (lift (ltAddSucc (ρ 0) (.var y)))
  · intro d
    obtain ⟨y,hy0,hy1,hy,db⟩:=ltWitnessAvoid (T:=T) (ρ 0) (ρ 1)
      (Γ.flatMap L2Logic.L2.Form.freeNumVars++(L2Logic.ACA0.Context.translate ρ tag13Vars).freeNumVars)
    have diff:=mp (lift db) d
    apply ex0Elim diff
    · let Δ:=Γ++[.eq (ρ 1) (.add (ρ 0) (.succ (.var y)))]
      let ν : Nat→NTerm:=fun i=>if i=2 then .var y else ρ i
      have eq : D T Δ (.eq (ρ 1) (.add (ρ 0) (.succ (.var y)))):=hyp (by simp [Δ])
      have addEq : D T Δ (.eq (.add (.succ (ρ 0)) (.var y)) (ρ 1)) :=
        eqTrans (liftPA (PALogic.PAControls.succ_add (ρ 0) (.var y)))
          (eqTrans (eqSymm (lift (.ax (.pa4 (ρ 0) (.var y))))) (eqSymm eq))
      have t0 : D T Δ (termGraph (.var 0) ν (ρ 0)):=(termVar 0 ν (ρ 0) Δ).mpr (by simpa [ν] using (eqRefl (T:=T) (Γ:=Δ) (ρ 0)))
      have t1 : D T Δ (termGraph (.var 1) ν (ρ 1)):=(termVar 1 ν (ρ 1) Δ).mpr (by simpa [ν] using (eqRefl (T:=T) (Γ:=Δ) (ρ 1)))
      have t2 : D T Δ (termGraph (.var 2) ν (.var y)):=(termVar 2 ν (.var y) Δ).mpr (by simpa [ν] using (eqRefl (T:=T) (Γ:=Δ) (.var y)))
      have ts :=termSuccGraph ν (.var 0) (ρ 0) t0
      have addVal : D T Δ (termGraph (plusTm (.succ (.var 0)) (.var 2)) ν (.add (.succ (ρ 0)) (.var y))) :=
        termOpIntro plus (push (.var 2) (push (.succ (.var 0)) Fin.elim0)) ν
          (push (.var y) (push (.succ (ρ 0)) Fin.elim0)) _ (fun i=>Fin.cases t2 (fun j=>Fin.cases ts (fun z=>Fin.elim0 z) j) i)
          (weaken (graphPlus (T:=T) (.succ (ρ 0)) (.var y)) (by simp))
      have prem :=eqIntro _ _ ν _ _ addVal t1 addEq
      have imp : D T [] (.imp (L2Logic.ACA0.Context.translate ν witnessEquation) (L2Logic.ACA0.Context.translate ν tag13Vars)):=praLiteralTransfer Source.tag13Backward ν
      have result : D T Δ (L2Logic.ACA0.Context.translate ν tag13Vars) :=
        mp (weaken imp (by simp)) prem
      have e : L2Logic.ACA0.Context.translate ν tag13Vars=L2Logic.ACA0.Context.translate ρ tag13Vars := by
        apply translateEnv
        intro i hi
        have bound : tag13Vars.bound=2:=by decide
        rw [bound] at hi
        have ne:i≠2:=by omega
        simp [ν,ne]
      exact e ▸ result
    · intro q h h'
      exact hy (List.mem_append_left _ (List.mem_flatMap.mpr ⟨q,h,h'⟩))
    · exact fun h=>hy (List.mem_append_right _ h)

#print axioms tag13VarsGraph
end ParameterFreeReaders.ObjectID.Named
