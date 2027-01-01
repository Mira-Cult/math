import OrdinalAnalysisAdaptersPAClockReflection436.TermContextProfile
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

def profileTermTarget (p:TermContextProfile):PR 2:=
  let t:PR 2:=.proj 0
  let a:PR 2:=.proj 1
  let o:=sourceO (p.source a)
  let e:=sourceE (p.source a)
  let n:=sourceN (p.source a)
  termSourceGoal o t e (p.context o e n (p.data a))

theorem profileTargetRead (p:TermContextProfile)(o t e n f:PR k)(v:Fin k→M)
    (he:VTerm (eval e v))(ht:at1 termHeightPR (eval t v)≠Z):
    at2 (profileTermTarget p) (eval t v) (p.packM (eval o v) (eval e v) (eval n v) (eval f v))=
      eval (termSourceGoal o t e (p.context o e n f)) v := by
  let w:=push (eval t v) (push (p.packM (eval o v) (eval e v) (eval n v) (eval f v)) Fin.elim0)
  let t':PR 2:=.proj 0
  let a:PR 2:=.proj 1
  let o':=sourceO (p.source a)
  let e':=sourceE (p.source a)
  let n':=sourceN (p.source a)
  let f':=p.data a
  have hT:eval t' w=eval t v:=by rw [Equations.proj];rfl
  have ha:eval a w=p.packM (eval o v) (eval e v) (eval n v) (eval f v):=by rw [Equations.proj];rfl
  obtain ⟨hO,hE,hN,hF⟩:=profileFields p a w _ _ _ _ ha
  have hg:eval (p.context o' e' n' f') w=eval (p.context o e n f) v:=by
    cases p with
    | full=>
      unfold TermContextProfile.context agreementContext
      rw [twoE,twoE,pairE,pairE,hO,hE,hN]
    | filtered m=>
      apply profileContextCross _ _ _ _ _ _ _ _ _ _ _ hO hE hN
      exact hF
  have hu:VTerm (eval (canonT t) v):=by rw [canonTE];exact (canonTValid _).mpr ht
  have hu':VTerm (eval (canonT t') w):=by rw [canonTE,hT];exact (canonTValid _).mpr ht
  have hU:eval (canonT t') w=eval (canonT t) v:=by rw [canonTE,canonTE,hT]
  have hr:=termGraphCross o' t' e' (canonT t') o t e (canonT t) w v (hE.symm ▸ he) he hu' hu hO hT hE hU
  change eval (termSourceGoal o' t' e' (p.context o' e' n' f')) w=_
  unfold termSourceGoal
  simp only [mkImp,canonFE,imp,binModel,rawModel,hg,hr]
#print axioms profileTargetRead
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
