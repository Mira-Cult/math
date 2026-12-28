import PRALogic.Automation

/-! One combined real client: typed program → mathematical obligations →
literal object proof, together with contextual propositional and numerical
roster regressions. No historical recoder imports. -/
set_option autoImplicit false
namespace PRALogic.AutomationTests
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.PRA.Object Aperture.PRA.Object.Automation
open PRALogic.ModelAutomation

/-- Context extraction and propositional proof construction without
writing a skeleton, an implication proof, or a membership proof. -/
theorem contextProof (A : Theory) (Γ : List Fm) (p q r : Fm) :
    Derives A (p :: (.imp p q) :: (.imp p (.imp q r)) :: Γ) r := by
  pra_prop

theorem unrelatedRejected (A : Theory) (Γ : List Fm) (p q : Fm)
    (d : Derives A Γ (.imp p q)) : Derives A Γ (.imp p q) := by
  fail_if_success pra_prop
  exact d

theorem equalityRejected (A : Theory) (Γ : List Fm) (t u : Tm)
    (d : Derives A Γ (.eq t u)) : Derives A Γ (.eq t u) := by
  fail_if_success pra_prop
  exact d

/-- A real computed certificate toggles 1↔0. It is described once,
including one certificate-aware monitor and one stage-only monitor. -/
def cField : Expr 3 := .var ((0 : Fin 1).succ.succ)
def toggleValid : Expr 3 := Expr.choose (Expr.un pred cField) (Expr.numeral 1) (Expr.numeral 0)
def togglePlan : ProtocolPlan where
  check := .var 0
  initial := .var 0
  update := Expr.choose cField (Expr.numeral 1) (Expr.numeral 0)
  valid := toggleValid
  monitors := [.certificate toggleValid, .stage (Expr.parameter 0)]

/-- The command generates just four local arithmetic goals, solved
below in every PRA model. The compiler builds the actual Derives. -/
theorem endToEnd : Derives plain [] togglePlan.claim := by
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

/-- Planner plus routine prover: the actual two monitors are discharged
automatically, leaving exactly the arithmetic base/step. -/
theorem endToEndAuto : Derives plain [] togglePlan.claim := by
  protocol_auto togglePlan
  expect_obligations 2
  report_obligations
  · intro M _ _ x q
    simp only [ProtocolPlan.auth, togglePlan, model_clause] at q
    simp only [ProtocolPlan.validAt, ProtocolPlan.initValue, togglePlan, toggleValid, cField,
      model_clause, predE, q, O, predS, condZ]
  · intro M _ _ i x c _ _
    simp only [ProtocolPlan.validAt, ProtocolPlan.updateAt, togglePlan, toggleValid, cField,
      model_clause, predE]
    rcases casesZS c with rfl|⟨j,rfl⟩ <;> simp only [condZ,condS,predZ,predS,O]

/-- A mixed object plan: propositional residual closes automatically,
but the unrelated arithmetic equality remains an actual obligation. -/
theorem mixedResidual (A : Theory) (p : Fm) (t u : Tm)
    (h : Unit → Derives A [p] (.eq t u)) :
    Derives A [p] (p.conj (.eq t u)) := by
  pra_recipe_auto (Recipe.conjunction [p] p (.eq t u))
  expect_obligations 1
  exact h ()

/-- Deliberately unsupported constant-zero monitor: all three clauses
remain explicit. The conditional theorem assumes that monitor law from
the caller, rather than claiming it holds. -/
def unsupportedPlan : ProtocolPlan :=
  { togglePlan with monitors := [.stage (Expr.numeral 0)] }

theorem unsupportedMonitorStays
    (b : Unit → unsupportedPlan.Start) (s : Unit → unsupportedPlan.Step)
    (m : Unit → unsupportedPlan.MonitorLaw (.stage (Expr.numeral 0))) :
    Derives plain [] unsupportedPlan.claim := by
  protocol_auto unsupportedPlan
  expect_obligations 3
  · exact b ()
  · exact s ()
  · exact m ()

theorem exactCount : togglePlan.recipe.obligations.length = 4 := by
  rw [ProtocolPlan.obligationCount]; rfl

theorem exactClaim : togglePlan.claim =
    .imp (.eq (.one (.proj 0) (.var 0)) (.succ .zero))
      ((.eq (.two (togglePlan.monitorCode (.certificate toggleValid)) (.var 1) (.var 0)) (.succ .zero) : Fm).conj
       (.eq (.two (.proj 1) (.var 1) (.var 0)) (.succ .zero))) := rfl

theorem actualSecondCertificate {M : Type} [Ops M] [Model M] :
    togglePlan.certificate (S Z) (O : M) = Z := by
  rw [togglePlan.certificateSucc, togglePlan.certificateZero]
  simp only [ProtocolPlan.initValue,ProtocolPlan.updateAt,togglePlan,cField,model_clause,O,condS]

/-- A packed-record writer/reader assumes only the exact local
codec equations; every legal payload index follows uniformly. -/
theorem payloads {M : Type} [Ops M] {k : Nat}
    (p : RecordProgram k) (c : RecordCodec M)
    (h : RecordProgram.Exact p c) (tag a b d : PR k) (v : Fin k → M)
    (i : Fin 3) :
    eval (p.field (p.node tag [a,b,d]) (i.val+1)) v = eval ([a,b,d].get i) v :=
  RecordProgram.payloadReadback h tag [a,b,d] v i

open Aperture.PRA.RowRoster

/-- Actual threshold PR syntax; the declared row roster makes the
nested branch program and emits its three local proof goals. -/
def branchAt (i : Nat) (yes no : PR 3) : PR 3 :=
  ltIf (.proj 0) (constant i) yes no

theorem rosterProof (Row : Nat → PR 3 → Prop)
    (combine : BranchLaw Row branchAt)
    (a b c : PR 3) (ha : Row 9 a) (hb : Row 10 b) (hc : Row 11 c)
    (j : Nat) (lo : 9 ≤ j) (hi : j < 12) :
    Row j (branchAt 10 a (branchAt 11 b c)) := by
  row_roster (compile Row branchAt combine 9 a [b,c] j lo hi) <;> assumption

theorem rosterOmissionRejected (a b c : PR 3) :
    ¬ Checked (fun j (_ : PR 3) => j ≠ 10) (entries 9 [a,b,c]) := by
  intro h
  exact h.get (10,b) (by simp [entries]) rfl

#print axioms contextProof
#print axioms unrelatedRejected
#print axioms equalityRejected
#print axioms endToEnd
#print axioms endToEndAuto
#print axioms mixedResidual
#print axioms unsupportedMonitorStays
#print axioms exactCount
#print axioms exactClaim
#print axioms actualSecondCertificate
#print axioms payloads
#print axioms rosterProof
#print axioms rosterOmissionRejected
end PRALogic.AutomationTests
