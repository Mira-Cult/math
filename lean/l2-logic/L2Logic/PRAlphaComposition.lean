import L2Logic.PRAlphaHelpers

/-! Environment invariance of primitive graph syntax under a change
of witness-block allocation. Composition uses the actual quantified
graph syntax and all arities. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.Spec.TraceEncoding PALogic.PAControls PALogic.PRRepresentation

def GraphAlpha {m : Nat} (cf : (Fin m→Term)→Term→PALogic.Spec.PA.Form) : Prop :=
  ∀ (ts ts' : Fin m→Term) (out out' : Term) (e e' : Nat→Term) (n : Nat),
    (∀ i,renameTerm e (ts i)=renameTerm e' (ts' i)) →
    renameTerm e out=renameTerm e' out' →
    alphaEnv e (ofPA (cf ts out)) n=alphaEnv e' (ofPA (cf ts' out')) n

theorem alphaComp {m k : Nat}
    {cf : (Fin k→Term)→Term→PALogic.Spec.PA.Form}
    {cg : Fin k→(Fin m→Term)→Term→PALogic.Spec.PA.Form}
    (hf : GraphAlpha cf) (hg : ∀ i,GraphAlpha (cg i)) :
    GraphAlpha (compSyntax cf cg) := by
  intro ts ts' out out' e e' n hi ho
  let lo:=bound ts out
  let lo':=bound ts' out'
  let E:=bindRange e lo n k
  let E':=bindRange e' lo' n k
  let zs : Fin k→Term:=fun i=>.var (lo+i.val)
  let zs' : Fin k→Term:=fun i=>.var (lo'+i.val)
  change alphaEnv e (ofPA (quantify lo k (.and (conjList (List.ofFn fun i=>cg i ts (zs i)))
    (cf zs out)))) n =
    alphaEnv e' (ofPA (quantify lo' k (.and (conjList (List.ofFn fun i=>cg i ts' (zs' i)))
      (cf zs' out')))) n
  rw [alphaEnvQuantify,alphaEnvQuantify]
  change quantifyL2 n k (alphaEnv E (ofPA (.and (conjList (List.ofFn fun i=>cg i ts (zs i))) (cf zs out))) (n+k))=
    quantifyL2 n k (alphaEnv E' (ofPA (.and (conjList (List.ofFn fun i=>cg i ts' (zs' i))) (cf zs' out'))) (n+k))
  congr 1
  rw [alphaEnvAnd,alphaEnvAnd]
  have hi' (i : Fin m) : renameTerm E (ts i)=renameTerm E' (ts' i) := by
    rw [bindRangeLower e lo n k (ts i) (boundArg _ _ _),bindRangeLower e' lo' n k (ts' i) (boundArg _ _ _)]
    exact hi i
  have ho' : renameTerm E out=renameTerm E' out' := by
    rw [bindRangeLower e lo n k out (boundOut _ _),bindRangeLower e' lo' n k out' (boundOut _ _)]
    exact ho
  have hz (i : Fin k) : renameTerm E (zs i)=renameTerm E' (zs' i) := by
    exact (bindRangeSlot e lo n k i.val i.isLt).trans (bindRangeSlot e' lo' n k i.val i.isLt).symm
  rw [hf zs zs' out out' E E' (n+k) hz ho']
  rw [alphaEnvConjOfFn E E' (n+k) _ _ (fun i=>hg i ts ts' (zs i) (zs' i) E E' (n+k) hi' (hz i))]

#print axioms alphaComp
end L2Logic.ACA0.Context
