import ArithmeticProofPlans.Source
namespace ProofPlans.Tests
open Z3Source ProofPlans.Source

/-- A closed numerical-witness proof: assumptions and substitution computed. -/
def numericalGoal : Goal :=
  ⟨Ctx.z2,⟨[],[.all .nat (.ex .nat (.eqN (.var 0) (.var 1)))]⟩⟩
def numericalScript : Script :=
  .unary .allR (.unary (.exR (.num (.var 0))) (.close (.eqRefl .nat (.num (.var 0)))))
def numericalPlan : Plan Checked numericalGoal :=
  (elaborate numericalGoal numericalScript).get (by decide)
example : numericalPlan.obligations = [] := by decide
def numerical : Checked numericalGoal :=
  Plan.assemble Checked numericalPlan (by exact PUnit.unit)
example : numerical.val =
    .allR .nat (.ex .nat (.eqN (.var 0) (.var 1))) ⟨[],[]⟩
      (.exR .nat (.eqN (.var 0) (.var 1)) (.num (.var 0)) (.eqRefl .nat (.num (.var 0)))) := by
  decide

/-- Open proof under an actual numeric binder with ambient variable. Same
    printed formula in the side context is lifted and cannot escape. -/
def A : Fm := .eqN (.var 0) (.var 0)
def liftedGoal : Goal := ⟨[1,0],⟨[A],[.all .nat A]⟩⟩
def liftedScript : Script := .unary .allR .hole
def liftedPlan : Plan Checked liftedGoal :=
  (elaborate liftedGoal liftedScript).get (by decide)
example : liftedPlan.obligations =
  [⟨[2,0],⟨[.eqN (.var 1) (.var 1)],[A]⟩⟩] := by decide
def lifted : Checked liftedGoal :=
  Plan.assemble Checked liftedPlan (⟨.wkL (.eqN (.var 1) (.var 1)) (.eqRefl .nat (.num (.var 0))), by decide⟩, PUnit.unit)

/-- A real same-sort class comprehension and numeric induction: the high-level
    conjunction argument produces exactly its two object-theory obligations. -/
def phi : Fm := .eq .real (.setVar .nat 0) (.setVar .nat 0)
def inductionBody : Fm := .eqN (.add .zero (.var 0)) (.var 0)
def twoGoal : Goal := ⟨Ctx.z3,⟨[],[.and (compFormula .real phi) (indFormula inductionBody)]⟩⟩
def twoPlan : Plan Checked twoGoal :=
  (elaborate twoGoal (.binary .andR .hole .hole)).get (by decide)
example : twoPlan.obligations =
  [⟨Ctx.z3,⟨[],[compFormula .real phi]⟩⟩,⟨Ctx.z3,⟨[],[indFormula inductionBody]⟩⟩] := by decide
def two : Checked twoGoal :=
  Plan.assemble Checked twoPlan
    (⟨.comp .real phi, by decide⟩, ⟨.ind inductionBody, by decide⟩, PUnit.unit)

/-- Cut skeleton supplies only the cut formula. The actual shared antecedent
    and succedent of each premise are generated automatically. -/
def cutGoal : Goal := ⟨Ctx.z2,⟨[.bot],[.bot]⟩⟩
def cutPlan : Plan Checked cutGoal :=
  (elaborate cutGoal (.binary (.cut .bot) (.unary .wkR (.close .id)) (.unary .wkL (.close .id)))).get (by decide)
example : cutPlan.obligations = [] := by decide
def cutProof : Checked cutGoal := Plan.assemble Checked cutPlan PUnit.unit
example : cutProof.val = .cut .bot (.wkR .bot (.id .bot)) (.wkL .bot (.id .bot)) := by decide

-- Shape errors, a wrong existential witness sort, and higher-sort requests
-- forbidden by the current grade are rejected, not silently assumed.
example : (elaborate numericalGoal (.binary .allR .hole .hole)).isNone = true := by decide
example : (elaborate numericalGoal (.unary .allR (.unary (.exR (.setVar .nat 0)) .hole))).isNone = true := by decide
def badComp : Goal := ⟨Ctx.z2,⟨[],[compFormula .real phi]⟩⟩
example : (elaborate badComp (.close (.comp .real phi))).isNone = true := by decide
example : (elaborate cutGoal (.unary (.unfocusL 2) .hole)).isNone = true := by decide

#print axioms numerical
#print axioms lifted
#print axioms two
#print axioms cutProof
#print axioms rule
end ProofPlans.Tests
