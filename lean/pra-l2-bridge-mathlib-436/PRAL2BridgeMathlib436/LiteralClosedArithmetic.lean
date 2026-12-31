import PRAL2BridgeMathlib436.LiteralArithmeticAbsolute
import PRAL2BridgeMathlib436.LiteralFixedFreeVariables
import PRAL2BridgeMathlib436.LiteralFormulaScopeComputed
import L2Logic.AlphaEnvironmentFree

/-! Closed arithmetic truth is absolute for the literal coded model.
The proof covers arbitrary raw assignments and standard syntax, and
uses the actual scope-invariance induction for nonstandard assignments. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem fixedClosedScope {m : Nat} (p : PALogic.Spec.PA.Form) (closed : (ofPA p).freeNumVars=[])
    (a b c d : PR m) (ts : Fin m→Term) :
    D T Γ (graph (scopeGuard (fixedCode p) a b c d) ts (.num 1)) := by
  apply (graphFromModelEquality (scopeGuard (fixedCode p) a b c d) (constant 1) ?_ ts (.num 1)).mpr
  · exact graphCompIntro .succ (fun _=>.zero) ts (fun _=>.zero) (.num 1) (fun _=>eqRefl _) (eqRefl _)
  · intro M _ _ xs
    rw [constE,show (lit 1:M)=O from rfl]
    apply (scopeGuardIff (fixedCode p) a b c d xs).mpr
    unfold fixedCode
    rw [constE]
    refine ⟨fixedFormValid _,?_,?_⟩
    · intro i _ hn
      obtain ⟨j,hj,_⟩:=fixedNumFree (ofPA p) i hn
      rw [closed] at hj
      exact False.elim (List.not_mem_nil hj)
    · intro i _ hn
      exact False.elim (hn (fixedPASetFree p i))

theorem zeroLookupGraph {m : Nat} (ts : Fin m→Term) (i : Nat) :
    D T Γ (graph (lookupPR .zero (constant i)) ts .zero) := by
  apply (graphFromModelEquality (lookupPR .zero (constant i)) .zero ?_ ts .zero).mpr
  · exact eqRefl _
  · intro M _ _ xs
    rw [lookupPR,twoE,Equations.zero,constE]
    change lookupM Z (lit i)=Z
    exact lookupZero _

theorem fixedClosedArithmeticRead {m R S : Nat} (h : InstanceRules T Γ R S)
    (p : PALogic.Spec.PA.Form) (closed : (ofPA p).freeNumVars=[])
    (a b : PR m) (ts : Fin m→Term) :
    D T Γ ((satCode S (fixedCode p) a b).compile ts) ↔ D T Γ (ofPA p) := by
  apply (computedScopeIff h (fixedCode p) a b .zero .zero ts (fixedClosedScope p closed a b .zero .zero ts)).trans
  let P := ofPA p
  let used:=(List.ofFn ts).flatMap Term.vars++P.freeNumVars++boundNums P++Γ.flatMap L2.Form.freeNumVars
  let n:=freshVar used
  have low (v : Nat) (hv:v∈used) : v<n := by unfold n freshVar;have :=le_maxVar hv;omega
  have hp:NamesBelow P n:=by intro i hi;apply low;rcases List.mem_append.mp hi with hi|hi <;> simp [used,hi]
  have bt:TermsBelow ts n:=by
    intro j v hv;apply low
    have q:v∈(List.ofFn ts).flatMap Term.vars:=List.mem_flatMap.mpr ⟨ts j,List.mem_ofFn.mpr ⟨j,rfl⟩,hv⟩
    simp [used,q]
  have be:EnvBelow (fun _=>Term.zero) n:=by intro i v hv;cases hv
  have bc:ContextBelow Γ n:=by
    intro q hq v hv;apply low
    have w:v∈Γ.flatMap L2.Form.freeNumVars:=List.mem_flatMap.mpr ⟨q,hq,hv⟩
    simp [used,w]
  have r:=fixedArithmeticAbsolute h p .zero .zero ts (fun _=>Term.zero) n bt be bc (zeroLookupGraph ts)
  have env : alphaEnv (fun _=>Term.zero) P n=alphaEnv Term.var P n := by
    apply alphaEnvFreeCongr
    intro i hi
    change i∈(ofPA p).freeNumVars at hi
    rw [closed] at hi
    exact False.elim (List.not_mem_nil hi)
  change D T Γ ((satCode S (fixedCode p) .zero .zero).compile ts) ↔ D T Γ P
  rw [show alphaEnv (fun _=>Term.zero) (ofPA p) n=alphaNormalize P n from env.trans (alphaEnvIdentity P n hp)] at r
  obtain ⟨_,to',from'⟩:=alphaSpec (T:=T) P n hp
  exact r.trans ⟨fun q=>mp (weaken from' (by simp)) q,fun q=>mp (weaken to' (by simp)) q⟩

#print axioms fixedClosedArithmeticRead
end L2Logic.CodedOmega.Literal.L2Transfer
