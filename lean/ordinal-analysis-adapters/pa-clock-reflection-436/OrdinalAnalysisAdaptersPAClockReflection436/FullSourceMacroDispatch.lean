import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceMacroProper
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceBaseDispatch
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.FullSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix
open PALogic.Spec.PA.Signed.NormalizedMacro
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem macroChildExact {k:Nat}(m:SourceMacro)(s i d:PR k)(v:Fin k→M):
    eval (macroChild (macroIndex m) m s i d) v=
      SmallPadding.padM (macroRawChild m (eval s v) (eval i v) (eval d v))
        Z (commonTail m.rawFamily (eval s v) (eval i v)) Z (childTail m.rawFamily (eval s v) (eval i v)):=by
  let f:=m.rawFamily
  let a:=advance f (eval s v) (eval i v)
  have ek:eval (two (nextKindPR f) s i) v=F a:=by
    rw [twoE,nextKindPR];unfold at2;rw [oneE];rfl
  have ep:eval (two (nextPayloadPR f) s i) v=G a:=by
    rw [twoE,nextPayloadPR];unfold at2;rw [oneE];rfl
  unfold macroChild
  rw [SmallPadding.padRead,chooseE,ek,twoE,twoE,Equations.zero]
  have raw:macroRawChild m (eval s v) (eval i v) (eval d v)=
    (if F a=Z then macroNodeM (macroIndex m) m (G a) (eval d v) else
      if F a=O then UnifiedSource.leafM (lit 2) (G a) (eval d v) else G a):=rfl
  rw [raw]
  by_cases h:F a=Z
  · rw [h,condZ,ite_eq_left rfl,macroNodeRead,ep,macroNodeExact];rfl
  · rw [condNZ h,ite_eq_right h,eqIfE',constE,ek]
    by_cases h1:F a=O
    · rw [ite_eq_left (show F a=lit 1 from h1),ite_eq_left h1,UnifiedSource.leafNodeRead,constE,ep,←UnifiedSource.leafRead];rfl
    · rw [ite_eq_right (show F a≠lit 1 from h1),ite_eq_right h1,ep];rfl


theorem macroResult (m:SourceMacro)(s i d:M):
    let p:=macroNodeM (macroIndex m) m s d
    at2 rulePR p i=NormalizedMacro.ruleM m.rawFamily s i∧
    at2 predPR p i=SmallPadding.padM (macroRawChild m s i d) Z (commonTail m.rawFamily s i) Z (childTail m.rawFamily s i)∧
    at2 receiptPR p i=NormalizedMacro.receiptM m.rawFamily s i:=by
  dsimp only
  let p:=macroNodeM (macroIndex m) m s d
  have f:=nodeFields (lit 7:M) (NormalizedMacro.endM m.rawFamily s) (NormalizedMacro.rankM m.rawFamily s) Z Z (pairN (lit (macroIndex m)) s) d Z Z
  rw [←macroNodeExact] at f
  have ht:SourceLeaf.familyM p=lit (macroIndex m):=by unfold SourceLeaf.familyM SourceLeaf.familyP at1;rw [oneE];change F (at1 dataP p)=_;rw [f.2.2.2.2.2.1,fstPair]
  have hs:SourceLeaf.stateM p=s:=by unfold SourceLeaf.stateM SourceLeaf.stateP at1;rw [oneE];change G (at1 dataP p)=_;rw [f.2.2.2.2.2.1,sndPair]
  have eqS:eval (one SourceLeaf.stateP (.proj 0)) (push p (push i Fin.elim0))=s:=by rw [oneE,Equations.proj];exact hs
  have eqD:eval (one auxP (.proj 0)) (push p (push i Fin.elim0))=d:=by rw [oneE,Equations.proj];exact f.2.2.2.2.2.2.1
  have eqT:eval (one SourceLeaf.familyP (.proj 0)) (push p (push i Fin.elim0))=lit (macroIndex m):=by rw [oneE,Equations.proj];exact ht
  have nonzero: (lit (macroIndex m):M)≠Z:=by cases m <;> first | exact nL 5 0 (by decide) | exact nL 6 0 (by decide) | exact nL 7 0 (by decide) | exact nL 8 0 (by decide) | exact nL 9 0 (by decide)
  refine ⟨?_,?_,?_⟩
  · unfold rulePR at2;rw [chooseE,eqT,condNZ nonzero,macroChoiceRead m _ _ _ _ eqT,twoE,eqS,Equations.proj];rfl
  · unfold predPR at2;rw [chooseE,eqT,condNZ nonzero,macroChoiceRead m _ _ _ _ eqT,macroChildExact,eqS,eqD,Equations.proj]
    rfl
  · unfold receiptPR at2;rw [chooseE,eqT,condNZ nonzero,macroChoiceRead m _ _ _ _ eqT,twoE,eqS,Equations.proj];rfl

#print axioms macroResult
end PALogic.Spec.PA.Signed.Preproof.FullSource
