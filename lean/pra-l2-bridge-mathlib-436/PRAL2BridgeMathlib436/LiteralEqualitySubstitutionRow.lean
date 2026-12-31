import PRAL2BridgeMathlib436.LiteralInstantiationRows
import PRAL2BridgeMathlib436.LiteralEqualitySubstitutionTruth

/-! Truth of row ten of the actual source axiom checker, including the
original conjunction of both substitution-side guards. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}
attribute [local instance] Classical.propDecidable

def row10Guard : PR 1 := andPR (safeRowGuard true 0 1 3) (safeRowGuard true 0 2 3)
def row10Result : PR 1 := equalitySubCode (rowArg 0) (rowArg 1) (rowArg 2) (rowArg 3)

theorem rowGuardComponent {M : Type} [Ops M] [Model M] (p q : PR 1) (which : Bool) (xs : Fin 4→M)
    (h:eval (lift2 (axInputGuard (andPR p q))) xs=O) :
    eval (lift2 (axInputGuard (if which then q else p))) xs=O := by
  simp only [lift2M,at2,axInputGuard,nonzeroPRModel,oneE,at1,andPRModel] at h ⊢
  let ys:=Aperture.PRA.push (eval axInput (Aperture.PRA.push (xs 0) (Aperture.PRA.push (xs 1) Fin.elim0))) Fin.elim0
  change (if (if eval p ys=Z then Z else eval q ys)=Z then Z else O)=O at h
  change (if eval (if which then q else p) ys=Z then Z else O)=O
  have np:eval p ys≠Z:=by intro z;rw [ite_eq_left z,ite_eq_left rfl] at h;exact Equations.nz Z h.symm
  rw [ite_eq_right np] at h
  cases which
  · rw [ite_eq_right (show (false:Bool)≠true from by decide),ite_eq_right np]
  · exact h

theorem row10ResultModel {M : Type} [Ops M] [Model M] (xs : Fin 4→M) :
    eval (lift2 (one row10Result axInput)) xs=
      eval (equalitySubCode (lift2 (axArg 0)) (lift2 (axArg 1)) (lift2 (axArg 2)) (lift2 (axArg 3))) xs := by
  simp only [lift2M,at2,oneE,at1,row10Result,equalitySubCode,code2,pairE,constE,rowArg,listArgM,Equations.proj,axArg,subResult,twoE]
  rfl

theorem row10Truth {R S : Nat} (h:InstanceRules T Γ R S) (e n a b c : Term)
    (ok:D T Γ (graph axChecked (args2 e n) (.num 1))) (tag:D T Γ (graph (axTag 10) (args2 e n) (.num 1)))
    (dc:D T Γ (graph bodyConclusion (args2 e n) c)) : D T Γ (satAt S c a b) := by
  have facts:=axRowFacts ⟨10,by decide⟩ 4 [termHeightArg 1,termHeightArg 2,heightArg 3] row10Guard row10Result rfl (args2 e n) ok tag
  have vp:=axArgValidLift 3 e n a b (facts.heights _ (by simp))
  have vt:=axTermValidLift 1 e n a b (facts.heights _ (by simp))
  have vu:=axTermValidLift 2 e n a b (facts.heights _ (by simp))
  have g0: D T Γ (graph (lift2 (axInputGuard row10Guard)) (terms4 e n a b) (.num 1)):=
    (lift2Value _ e n a b _).mpr facts.guardValid
  have g1:D T Γ (graph (lift2 (axInputGuard (safeRowGuard true 0 1 3))) (terms4 e n a b) (.num 1)):=
    graphFromModelPredicateImp _ _ (fun _ _ _ xs e=>rowGuardComponent (safeRowGuard true 0 1 3) (safeRowGuard true 0 2 3) false xs e) _ g0
  have g2:D T Γ (graph (lift2 (axInputGuard (safeRowGuard true 0 2 3))) (terms4 e n a b) (.num 1)):=
    graphFromModelPredicateImp _ _ (fun _ _ _ xs e=>rowGuardComponent (safeRowGuard true 0 1 3) (safeRowGuard true 0 2 3) true xs e) _ g0
  have gt:=substitutionGuardFromFacts true 0 1 3 e n a b vp (fun _=>vt) g1
  have gu:=substitutionGuardFromFacts true 0 2 3 e n a b vp (fun _=>vu) g2
  have d:=computedEqualitySubstitution h (lift2 (axArg 0)) (lift2 (axArg 1)) (lift2 (axArg 2)) (lift2 (axArg 3)) (.proj 2) (.proj 3) (terms4 e n a b) vt vu gt gu
  have code:=schemaCodeReadback row10Result _ e n a b c (fun _ _ _ xs=>row10ResultModel xs) dc facts.conclusionMatches
  exact (satValue S _ (.proj 2) (.proj 3) (terms4 e n a b) c a b code (eqRefl _) (eqRefl _)).mp d

#print axioms row10Truth
end L2Logic.CodedOmega.Literal.L2Transfer
