import PRAL2BridgeMathlib436.QuantifierDistribution

/-! Exact raw arithmetic and set-index distribution schemas. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def distributionCode {m : Nat} (tag : Nat) (x p q : PR m) :=
  code2 3 (code2 tag x (code2 3 p q)) (code2 3 (code2 tag x p) (code2 tag x q))

def distributionRow (tag : Nat) : PR 1 := distributionCode tag (rowArg 0) (rowArg 1) (rowArg 2)

theorem rowDistributionModel {M : Type} [Ops M] [Model M] (tag : Nat) (xs : Fin 4→M) :
    eval (lift2 (one (distributionRow tag) axInput)) xs=
      eval (distributionCode tag (lift2 (axArg 0)) (lift2 (axArg 1)) (lift2 (axArg 2))) xs := by
  simp only [lift2M,at2,oneE,at1,distributionRow,distributionCode,code2,pairE,constE,rowArg,listArgM,Equations.proj,axArg]
  rfl

theorem rowDistributionTruth {R S : Nat} (h : InstanceRules T Γ R S) (i : Fin literalRows.length)
    (tagQ : Nat) (ht:tagQ=5∨tagQ=6)
    (row : literalRows[i]=rowPR 3 [heightArg 1,heightArg 2] (constant 1) (distributionRow tagQ))
    (e n a b c : Term) (ok:D T Γ (graph axChecked (args2 e n) (.num 1)))
    (tag:D T Γ (graph (axTag i.val) (args2 e n) (.num 1))) (dc:D T Γ (graph bodyConclusion (args2 e n) c)) :
    D T Γ (satAt S c a b) := by
  have facts:=axRowFacts i 3 [heightArg 1,heightArg 2] (constant 1) (distributionRow tagQ) row (args2 e n) ok tag
  have vp:=axArgValidLift 1 e n a b (facts.heights _ (by simp))
  have vq:=axArgValidLift 2 e n a b (facts.heights _ (by simp))
  have d:=computedQuantDistribution h tagQ ht (.proj 2) (.proj 3) (lift2 (axArg 0)) (lift2 (axArg 1)) (lift2 (axArg 2)) (terms4 e n a b) vp vq
  have g:=schemaCodeReadback (distributionRow tagQ) _ e n a b c (fun _ _ _ xs=>rowDistributionModel tagQ xs) dc facts.conclusionMatches
  exact (satValue S _ (.proj 2) (.proj 3) (terms4 e n a b) c a b g (eqRefl _) (eqRefl _)).mp d

theorem row3Truth {R S : Nat} (h : InstanceRules T Γ R S) (e n a b c : Term)
    (ok:D T Γ (graph axChecked (args2 e n) (.num 1)))
    (tag:D T Γ (graph (axTag 3) (args2 e n) (.num 1))) (dc:D T Γ (graph bodyConclusion (args2 e n) c)) :
    D T Γ (satAt S c a b) :=
  rowDistributionTruth h ⟨3,by decide⟩ 5 (Or.inl rfl) rfl e n a b c ok tag dc

theorem row6Truth {R S : Nat} (h : InstanceRules T Γ R S) (e n a b c : Term)
    (ok:D T Γ (graph axChecked (args2 e n) (.num 1)))
    (tag:D T Γ (graph (axTag 6) (args2 e n) (.num 1))) (dc:D T Γ (graph bodyConclusion (args2 e n) c)) :
    D T Γ (satAt S c a b) :=
  rowDistributionTruth h ⟨6,by decide⟩ 6 (Or.inr rfl) rfl e n a b c ok tag dc

#print axioms row3Truth
#print axioms row6Truth
end L2Logic.CodedOmega.Literal.L2Transfer
