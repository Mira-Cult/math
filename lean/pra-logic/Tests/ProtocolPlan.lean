import PRALogic.ModelAutomation.ProtocolPlan

namespace PRALogic.ModelAutomation.ProtocolPlanTests
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.PRA.Object Aperture.PRA.Object.Automation

-- One concrete certificate plan, genuine toggling computed state.
def cField : Expr 3 := .var ((0 : Fin 1).succ.succ)
def toggleValid : Expr 3 := Expr.choose (Expr.un pred cField) (Expr.numeral 1) (Expr.numeral 0)
def togglePlan : ProtocolPlan where
  check := .var 0
  initial := .var 0
  update := Expr.choose cField (Expr.numeral 1) (Expr.numeral 0)
  valid := toggleValid
  monitors := [.certificate toggleValid, .stage (Expr.parameter 0)]

-- Exactly two local arithmetic cases, not a supplied global theorem.
theorem toggleLocals (M : Type) [Ops M] [Model M] (x : M) : togglePlan.Local x := by
  constructor
  · intro q
    simp only [ProtocolPlan.auth, togglePlan, model_clause] at q
    simp only [ProtocolPlan.validAt, ProtocolPlan.initValue, togglePlan, toggleValid, cField,
      model_clause, predE, q, O, predS, condZ]
  · intro i c _ _
    simp only [ProtocolPlan.validAt, ProtocolPlan.updateAt, togglePlan, toggleValid, cField,
      model_clause, predE]
    rcases casesZS c with rfl|⟨j,rfl⟩ <;> simp only [condZ,condS,predZ,predS,O]

-- Each monitor consumes the exact local invariant or input, not a global
-- theorem. The first depends genuinely on the computed changing certificate.
theorem toggleLive : togglePlan.Live := by
  intro M _ _ e he i x c q v
  simp only [togglePlan, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl
  · exact v
  · exact q

theorem toggleObject : Derives plain [] togglePlan.claim :=
  togglePlan.derive toggleLocals toggleLive

-- The high-level command generates precisely four mathematical goals:
-- base, successor, computed-certificate monitor, then authenticated-input
-- monitor. No object formula, fresh variable, QF judgement or monitor-list
-- membership is authored here.
theorem toggleGenerated : Derives plain [] togglePlan.claim := by
  protocol_plan togglePlan
  · intro M _ _ x q
    simp only [ProtocolPlan.auth, togglePlan, model_clause] at q
    simp only [ProtocolPlan.validAt, ProtocolPlan.initValue, togglePlan, toggleValid, cField,
      model_clause, predE, q, O, predS, condZ]
  · intro M _ _ i x c _ _
    simp only [ProtocolPlan.validAt, ProtocolPlan.updateAt, togglePlan, toggleValid, cField,
      model_clause, predE]
    rcases casesZS c with rfl|⟨j,rfl⟩ <;> simp only [condZ,condS,predZ,predS,O]
  · intro M _ _ i x c q v
    exact v
  · intro M _ _ i x c q v
    exact q

theorem toggleCount : togglePlan.recipe.obligations.length = 4 := by
  rw [ProtocolPlan.obligationCount]; rfl

theorem toggleGoals :
    let p := togglePlan.protocol
    let inp := protocolInput p
    let inv := protocolMatrix p
    let k := Recipe.fresh [inp] inv
    togglePlan.recipe.obligations =
      [⟨[inp], inv.plug .zero⟩,
       ⟨inv.plug (.var k)::[inp], inv.plug (.succ (.var k))⟩,
       ⟨inv.plug (.var 1)::[inp], monitor (togglePlan.monitorCode (.certificate toggleValid))⟩,
       ⟨inv.plug (.var 1)::[inp], monitor (.proj 1)⟩] := by
  rw [togglePlan.obligationRoster]
  rfl

theorem toggleClaimExact : togglePlan.claim =
    .imp (.eq (.one (.proj 0) (.var 0)) (.succ .zero))
      ((.eq (.two (togglePlan.monitorCode (.certificate toggleValid)) (.var 1) (.var 0)) (.succ .zero) : Fm).conj
       (.eq (.two (.proj 1) (.var 1) (.var 0)) (.succ .zero))) := rfl

-- Nontrivial recurrence observations in every model: 1,0,1 on input 1.
theorem toggleFirst {M : Type} [Ops M] [Model M] :
    togglePlan.certificate Z (O : M) = O := togglePlan.certificateZero O

theorem toggleSecond {M : Type} [Ops M] [Model M] :
    togglePlan.certificate (S Z) (O : M) = Z := by
  rw [togglePlan.certificateSucc, toggleFirst]
  simp only [ProtocolPlan.updateAt,togglePlan,cField,model_clause,O,condS]

theorem toggleThird {M : Type} [Ops M] [Model M] :
    togglePlan.certificate (S (S Z)) (O : M) = O := by
  rw [togglePlan.certificateSucc, toggleSecond]
  simp only [ProtocolPlan.updateAt,togglePlan,cField,model_clause,O,condZ]

-- Exact source-shaped generic protocol already used in PRALocal. The original
-- check, initial, valid, update and two arbitrary literal monitors remain the
-- same terms (including argument order in the object sentence).
-- Its local arithmetic premises are not supplied by this demonstration.
theorem sourceShape (q : Protocol) (a b : PR 2)
    (locals : ∀ (M : Type) [Ops M] [Model M], ∀ x : M, q.Local x)
    (live : ∀ (M : Type) [Ops M] [Model M], ∀ d ∈ [a,b], ∀ i x c : M,
      at1 q.check x = O → at3 q.valid i x c = O → at2 d i x = O) :
    Derives plain [] (Fm.imp (.eq (.one q.check (.var 0)) (.succ .zero))
      ((.eq (.two a (.var 1) (.var 0)) (.succ .zero) : Fm).conj
       (.eq (.two b (.var 1) (.var 0)) (.succ .zero)))) := by
  change Derives plain [] (protocolObservedClaim q [a,b])
  rw [← ProtocolPlan.ofProtocol_claim]
  protocol_plan (ProtocolPlan.ofProtocol q [a,b])
  · intro M _ _ x
    exact (locals M x).start
  · intro M _ _ i x c
    exact (locals M x).step i c
  · intro M _ _ i x c h v
    exact live M a (by simp) i x c h v
  · intro M _ _ i x c h v
    exact live M b (by simp) i x c h v

#print axioms ProtocolPlan.certExact
#print axioms ProtocolPlan.certificateZero
#print axioms ProtocolPlan.certificateSucc
#print axioms ProtocolPlan.invariantValue
#print axioms ProtocolPlan.checked
#print axioms ProtocolPlan.monitorExact
#print axioms ProtocolPlan.obligationRoster
#print axioms ProtocolPlan.obligationCount
#print axioms ProtocolPlan.derive
#print axioms ProtocolPlan.ofProtocol_claim
#print axioms toggleLocals
#print axioms toggleLive
#print axioms ProtocolPlan.derivePlan
#print axioms toggleGenerated
#print axioms toggleObject
#print axioms toggleCount
#print axioms toggleGoals
#print axioms toggleClaimExact
#print axioms toggleFirst
#print axioms toggleSecond
#print axioms toggleThird
#print axioms sourceShape
end PRALogic.ModelAutomation.ProtocolPlanTests
