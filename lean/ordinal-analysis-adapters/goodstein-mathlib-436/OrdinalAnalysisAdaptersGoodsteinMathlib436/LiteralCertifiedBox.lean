import OrdinalAnalysisAdaptersGoodsteinMathlib436.LiteralCertifiedCollection

/-! Closed, literal totality of the finite-box certificate search in
ACA₀ plus the coded omega-model sentence and the proved arithmetic
extra axiom. Bounds are actual Cantor pair codes; all raw pair
indices below the bound receive evaluator witnesses. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.CodedOmega L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic Aperture.PRA.Packed.Parametric
variable {T : L2Logic.L2.Form→Prop} {Γ : List L2Logic.L2.Form}

def boxBound : PR 1:=inc (Aperture.Code.pair (.proj 0) (.proj 0))
def boxCheck (extra:PALogic.Spec.PA.Form) (d:PR 3) : PR 2 :=
  three (witnessGuard (guardedPoint extra d)) (one boxBound (.proj 0)) (.proj 0) (.proj 1)

def boxBody (extra:PALogic.Spec.PA.Form) (d:PR 3) : Relation 2 :=
  .check (two (boxCheck extra d) (.proj 1) (.proj 0))

theorem boxBodyRead (extra:PALogic.Spec.PA.Form) (d:PR 3) (x w:Term) :
    D T Γ ((boxBody extra d).compile (terms2 w x)) ↔ D T Γ (graph (boxCheck extra d) (terms2 x w) (.num 1)) := by
  let ps : Fin 2→PR 2:=Fin.cases (.proj 1) (fun _=>.proj 0)
  let ts:=terms2 w x
  let zs:=terms2 x w
  have ds:∀ i,D T Γ (graph (ps i) ts (zs i)):=by
    intro i
    refine Fin.cases (motive:=fun i=>D T Γ (graph (ps i) ts (zs i))) (eqRefl x)
      (fun j=>Fin.cases (eqRefl w) (fun z=>Fin.elim0 z) j) i
  exact graphCompValues (boxCheck extra d) ps ts zs (.num 1) ds

theorem boxSearchTotal {R S : Nat} (h:ModelClauses T Γ R S) (extra:PALogic.Spec.PA.Form) (d:PR 3)
    (et:ExtraTruth T Γ S (.num (formCode (extraFormula extra)))) (X:Nat) :
    D T Γ ((Relation.existsR (boxBody extra d)).compile (fun _=>.var X)) := by
  let ts:Fin 1→Term:=fun _=>.var X
  let goal:=(Relation.existsR (boxBody extra d)).compile ts
  let f:=guardedPoint extra d
  apply withGraphValue boxBound ts goal []
  intro n _ b
  let Δ:=Γ++[graph boxBound ts (.var n)]
  have E:∀ p∈Γ,p∈Δ:=fun p hp=>List.mem_append_left _ hp
  have et':ExtraTruth T Δ S (.num (formCode (extraFormula extra))):=fun a b=>weaken (et a b) E
  have all:=certifiedCollection (ModelClauses.weaken' h E) extra d et' X
  have ex:=Relation.allCompileElim (Relation.existsR (collectionBody f)) ts (.var n) all
  apply Relation.existsCompileElimFresh (collectionBody f) (terms2 (.var n) (.var X)) goal ex []
  intro w _ _ _ _
  let Θ:=Δ++[(collectionBody f).compile (terms3 (.var w) (.var n) (.var X))]
  have E1:∀ p∈Δ,p∈Θ:=fun p hp=>List.mem_append_left _ hp
  have good:D T Θ (graph (witnessGuard f) (terms3 (.var n) (.var X) (.var w)) (.num 1)):=
    (collectionBodyRead f (.var w) (.var n) (.var X)).mp (hyp (by simp [Θ]))
  let us:=terms2 (.var X) (.var w)
  let vs:=terms3 (.var n) (.var X) (.var w)
  have b':D T Θ (graph (one boxBound (.proj 0)) us (.var n)):=
    (graphCompValues boxBound (fun _=>.proj 0) us ts (.var n) (fun _=>eqRefl _)).mpr (weaken b E1)
  let ps : Fin 3→PR 2:=Fin.cases (one boxBound (.proj 0)) (Fin.cases (.proj 0) (fun _=>.proj 1))
  have ds:∀ i,D T Θ (graph (ps i) us (vs i)):=by
    intro i
    refine Fin.cases (motive:=fun i=>D T Θ (graph (ps i) us (vs i))) b'
      (fun j=>Fin.cases (eqRefl (.var X)) (fun k=>Fin.cases (eqRefl (.var w)) (fun z=>Fin.elim0 z) k) j) i
  have c:D T Θ (graph (boxCheck extra d) us (.num 1)):=
    (graphCompValues (witnessGuard f) ps us vs (.num 1) ds).mpr good
  exact Relation.existsCompileIntro (boxBody extra d) ts (.var w)
    ((boxBodyRead extra d (.var X) (.var w)).mpr c)

def boxTotalityFormula (extra:PALogic.Spec.PA.Form) (d:PR 3) : L2Logic.L2.Form :=
  (Relation.all (Relation.existsR (boxBody extra d))).compile Fin.elim0

theorem omegaBoxSearchTotal (omegaProof:L2Logic.ACA0.Derives T omegaSentence)
    (extra:PALogic.Spec.PA.Form) (d:PR 3) (closed:(extraFormula extra).freeNumVars=[])
    (extraProof:L2Logic.ACA0.Derives T (extraFormula extra)) :
    L2Logic.ACA0.Derives T (boxTotalityFormula extra d) := by
  apply openOmega omegaProof
  · let Δ:=[modelBody 0 1]
    have h:=extractModelClauses (T:=T) (Γ:=Δ) (R:=0) (S:=1) (hyp (by simp [Δ]))
    have et:=closedExtraTruth (instanceRules h) (totalityFormula extra) closed (lift extraProof)
    apply Relation.allCompileIntroFresh (Relation.existsR (boxBody extra d)) Fin.elim0 []
    intro X _ _ _
    exact boxSearchTotal h extra d et X
  · rw [boxTotalityFormula,Relation.compile_setVars]
    simp [Relation.setVars,Relation.existsR,boxBody]
  · rw [boxTotalityFormula,Relation.compile_setVars]
    simp [Relation.setVars,Relation.existsR,boxBody]

#print axioms omegaBoxSearchTotal
end OrdinalProperties.Goodstein.Coded
