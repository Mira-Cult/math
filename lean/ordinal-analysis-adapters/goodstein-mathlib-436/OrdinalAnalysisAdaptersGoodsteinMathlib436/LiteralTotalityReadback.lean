import OrdinalAnalysisAdaptersGoodsteinMathlib436.LiteralDynamicReadback
import PRAL2BridgeMathlib436.LiteralArithmeticAbsolute

/-! The exact dynamically printed program-totality formula has
literal coded-model satisfaction equivalent to the ambient evaluator
totality formula with the original numerical input parameter. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.CodedOmega L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2Logic.L2.Form→Prop} {Γ : List L2Logic.L2.Form}
attribute [local instance] Classical.propDecidable

def parameterEnv (e : Term) (i : Nat) : Term := if i=2 then e else .zero
def ambientTotality (d : PR 3) (e : Term) (x k : Nat) : L2Logic.L2.Form :=
  .all0 x (.ex0 k (graph d (v3 e (.var x) (.var k)) (.num 1)))

theorem parameterLookup (e : Term) (i : Nat) :
    D T Γ (graph (lookupPR parameterAssignment (constant i)) (fun _=>e) (parameterEnv e i)) := by
  by_cases h:i=2
  · apply (graphFromModelEquality (lookupPR parameterAssignment (constant i)) (.proj 0) ?_ (fun _=>e) (parameterEnv e i)).mpr
    · rw [parameterEnv,ite_eq_left h];exact eqRefl _
    · intro M _ _ xs
      have en:eval numeralCodePR xs=numeralM (xs 0):=by
        unfold numeralM;congr 1;funext i;exact Fin.cases rfl (fun j=>Fin.elim0 j) i
      simp only [lookupPR,twoE,constE,parameterAssignment,subAProgModel,subUpdateA,ite_true,Equations.zero,Equations.proj,en,numeralEvalM]
      change lookupM (updateWord (lit 2) (xs 0) Z) (lit i)=xs 0
      rw [lookupUpdate,ite_eq_left (congrArg lit h.symm)]
  · apply (graphFromModelEquality (lookupPR parameterAssignment (constant i)) .zero ?_ (fun _=>e) (parameterEnv e i)).mpr
    · rw [parameterEnv,ite_eq_right h];exact eqRefl _
    · intro M _ _ xs
      have en:eval numeralCodePR xs=numeralM (xs 0):=by
        unfold numeralM;congr 1;funext i;exact Fin.cases rfl (fun j=>Fin.elim0 j) i
      simp only [lookupPR,twoE,constE,parameterAssignment,subAProgModel,subUpdateA,ite_true,Equations.zero,en,numeralEvalM]
      change lookupM (updateWord (lit 2) (xs 0) Z) (lit i)=Z
      rw [lookupUpdate,ite_eq_right (fun e=>h (litInjective _ _ e.symm)),lookupZero]

theorem totalityAlpha (d : PR 3) (e : Term) (x k n : Nat)
    (hx:x∉e.vars) (hk:k∉e.vars) (ne:x≠k) :
    alphaEnv (parameterEnv e) (ofPA (totalityTemplate d)) n =
      alphaEnv Term.var (ambientTotality d e x k) n := by
  change L2Logic.L2.Form.all0 n (.ex0 (n+1)
      (alphaEnv (updateEnv (updateEnv (parameterEnv e) 0 (.var n)) 1 (.var (n+1)))
        (graph d (v3 (.var 2) (.var 0) (.var 1)) (.num 1)) (n+2))) =
    .all0 n (.ex0 (n+1)
      (alphaEnv (updateEnv (updateEnv Term.var x (.var n)) k (.var (n+1)))
        (graph d (v3 e (.var x) (.var k)) (.num 1)) (n+2)))
  congr 2
  apply compileAlpha
  · intro i
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun l=>Fin.cases ?_ (fun z=>Fin.elim0 z) l) j) i
    · have h : renameTerm (updateEnv (updateEnv Term.var x (.var n)) k (.var (n+1))) e=e:=by
        apply (renameTermCongr e ?_).trans (renameTermId e)
        intro v hv
        have h1:v≠x:=fun q=>hx (q ▸ hv)
        have h2:v≠k:=fun q=>hk (q ▸ hv)
        simp [updateEnv,h1,h2]
      change e=renameTerm _ e
      exact h.symm
    · change Term.var n=updateEnv (updateEnv Term.var x (.var n)) k (.var (n+1)) x
      simp [updateEnv,ne]
    · change Term.var (n+1)=updateEnv (updateEnv Term.var x (.var n)) k (.var (n+1)) k
      simp [updateEnv]
  · rfl

theorem printedTotalityRead {R S : Nat} (h:InstanceRules T Γ R S) (d : PR 3) (e : Term) (x k : Nat)
    (hx:x∉e.vars) (hk:k∉e.vars) (ne:x≠k) :
    D T Γ ((satCode S (totalityPrinter d) .zero .zero).compile (fun _=>e)) ↔
      D T Γ (ambientTotality d e x k) := by
  apply (printerAsSubstitution d S e).trans
  apply (computedSubstitutionIff h true (fixedCode (totalityTemplate d)) (constant 2) numeralCodePR .zero .zero (fun _=>e) (totalitySubGuard d e)).trans
  let P:=ambientTotality d e x k
  let used:=e.vars++P.freeNumVars++boundNums P++Γ.flatMap L2Logic.L2.Form.freeNumVars
  let n:=freshVar used
  have low (v : Nat) (h:v∈used):v<n:=by unfold n freshVar;have :=le_maxVar h;omega
  have hp:NamesBelow P n:=by intro v hv;apply low;rcases List.mem_append.mp hv with hv|hv <;> simp [used,hv]
  have bt:TermsBelow (fun _ : Fin 1=>e) n:=fun i v hv=>low v (by simp [used,hv])
  have be:EnvBelow (parameterEnv e) n:=by
    intro i v hv
    by_cases h:i=2
    · rw [parameterEnv,ite_eq_left h] at hv
      exact low v (by simp [used,hv])
    · rw [parameterEnv,ite_eq_right h] at hv
      cases hv
  have bc:ContextBelow Γ n:=fun p hf v hv=>low v (by
    have w:v∈Γ.flatMap L2Logic.L2.Form.freeNumVars:=List.mem_flatMap.mpr ⟨p,hf,hv⟩
    simp [used,w])
  have r:=fixedArithmeticAbsolute h (totalityTemplate d) parameterAssignment .zero (fun _=>e) (parameterEnv e) n bt be bc (parameterLookup e)
  change D T Γ ((satCode S (fixedCode (totalityTemplate d)) parameterAssignment .zero).compile (fun _=>e)) ↔ D T Γ P
  rw [totalityAlpha d e x k n hx hk ne,alphaEnvIdentity _ _ hp] at r
  obtain ⟨_,to',from'⟩:=alphaSpec (T:=T) P n hp
  exact r.trans ⟨fun q=>mp (weaken from' (by simp)) q,fun q=>mp (weaken to' (by simp)) q⟩

#print axioms totalitySubGuard
#print axioms printedTotalityRead
end OrdinalProperties.Goodstein.Coded
