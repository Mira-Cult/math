import PRAL2BridgeMathlib436.LiteralFiniteWitnessObject
import PRAL2BridgeMathlib436.LiteralArithmeticAbsolute
import L2Logic.RelationExistential
import L2Logic.RelationOrdinaryInduction

/-! Literal finite numerical collection of an everywhere available
witness. No global choice or externally supplied enumeration: the
witness is extended in the original object induction. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic Aperture.PRA.Packed.Parametric
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem collectFiniteWitnesses (f:PR 3) (x:Term)
    (total:D T Γ ((Relation.all (Relation.existsR (witnessBody f))).compile (fun _=>x))) :
    D T Γ ((Relation.all (Relation.existsR (collectionBody f))).compile (fun _=>x)) := by
  let r:=Relation.existsR (collectionBody f)
  apply Relation.compileInduction r (fun _=>x)
  · apply Relation.existsCompileIntro (collectionBody f) (terms2 .zero x) .zero
    exact (collectionBodyRead f .zero .zero x).mpr (collectionBase f x)
  · intro n _ _
    let Δ:=Γ++[r.compile (terms2 (.var n) x)]
    let goal:=r.compile (terms2 (.succ (.var n)) x)
    have E:∀ p∈Γ,p∈Δ:=fun p hp=>List.mem_append_left _ hp
    have old:D T Δ (r.compile (terms2 (.var n) x)):=hyp (by simp [Δ])
    apply Relation.existsCompileElimFresh (collectionBody f) (terms2 (.var n) x) goal old [n]
    intro w _ _ _ _
    let Θ:=Δ++[(collectionBody f).compile (terms3 (.var w) (.var n) x)]
    have E1:∀ p∈Δ,p∈Θ:=fun p hp=>List.mem_append_left _ hp
    have h1:D T Θ (graph (witnessGuard f) (terms3 (.var n) x (.var w)) (.num 1)):=
      (collectionBodyRead f (.var w) (.var n) x).mp (hyp (by simp [Θ]))
    have ex:D T Θ ((Relation.existsR (witnessBody f)).compile (terms2 (.var n) x)):=
      Relation.allCompileElim (Relation.existsR (witnessBody f)) (fun _=>x) (.var n) (weaken (weaken total E) E1)
    apply Relation.existsCompileElimFresh (witnessBody f) (terms2 (.var n) x) goal ex [w,n]
    intro k _ _ _ _
    let Φ:=Θ++[(witnessBody f).compile (terms3 (.var k) (.var n) x)]
    have E2:∀ p∈Θ,p∈Φ:=fun p hp=>List.mem_append_left _ hp
    have h2:D T Φ (graph f (terms3 (.var n) x (.var k)) (.num 1)):=
      (witnessBodyRead f (.var k) (.var n) x).mp (hyp (by simp [Φ]))
    apply withGraphValue witnessPush (terms3 (.var n) (.var k) (.var w)) goal [n,w,k]
    intro v _ hw
    let Ψ:=Φ++[graph witnessPush (terms3 (.var n) (.var k) (.var w)) (.var v)]
    have E3:∀ p∈Φ,p∈Ψ:=fun p hp=>List.mem_append_left _ hp
    have step:=collectionStep f (.var n) x (.var w) (.var k) (.var v)
      (weaken (weaken h1 E2) E3) (weaken h2 E3) hw
    exact Relation.existsCompileIntro (collectionBody f) (terms2 (.succ (.var n)) x) (.var v)
      ((collectionBodyRead f (.var v) (.succ (.var n)) x).mpr step)

#print axioms collectFiniteWitnesses
end L2Logic.CodedOmega.Literal.L2Transfer
