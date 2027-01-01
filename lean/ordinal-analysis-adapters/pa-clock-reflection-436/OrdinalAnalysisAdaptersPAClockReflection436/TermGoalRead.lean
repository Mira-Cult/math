import OrdinalAnalysisAdaptersPAClockReflection436.SourceTermGraph
import OrdinalAnalysisAdaptersPASchematic436.GraphTermCross
import OrdinalAnalysisAdaptersPAClockReflection436.SourceAgreementRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k l:Nat}

def sourceParameter {k:Nat}(o e n:PR k):PR k:=Aperture.Code.pair o (Aperture.Code.pair e n)
def sourceO (p:PR k):PR k:=one first p
def sourceE (p:PR k):PR k:=one first (one second p)
def sourceN (p:PR k):PR k:=one second (one second p)

def termTarget : PR 2 :=
  let t:PR 2:=.proj 0
  let p:PR 2:=.proj 1
  let o:=sourceO p
  let e:=sourceE p
  let n:=sourceN p
  termSourceGoal o t e (agreementContext o e n)

theorem termGraphCross (o t e u:PR k)(o' t' e' u':PR l)(v:Fin k→M)(w:Fin l→M)
    (he:VTerm (eval e v))(he':VTerm (eval e' w))(hu:VTerm (eval u v))(hu':VTerm (eval u' w))
    (hO:eval o v=eval o' w)(hT:eval t v=eval t' w)(hE:eval e v=eval e' w)(hU:eval u v=eval u' w):
    eval (termGraph o t e u) v=eval (termGraph o' t' e' u') w:=by
  unfold termGraph
  apply graphTermCross
  · intro i;exact Fin.cases (numeralAtValid _ _) (fun _=>he) i
  · intro i;exact Fin.cases (numeralAtValid _ _) (fun _=>he') i
  · exact hu
  · exact hu'
  · intro i;refine Fin.cases ?_ (fun _=>hE) i
    simp only [Fin.cases_zero,numeralAt,oneE,hT]
  · exact hU
  · exact hO

theorem sourceParameterFields (o e n:PR k)(v:Fin k→M):
    eval (sourceO (sourceParameter o e n)) v=eval o v ∧
    eval (sourceE (sourceParameter o e n)) v=eval e v ∧
    eval (sourceN (sourceParameter o e n)) v=eval n v := by
  simp [sourceO,sourceE,sourceN,sourceParameter,oneE,pairE,fE,gE,fstPair,sndPair]

theorem termTargetRead (o t e n:PR k)(v:Fin k→M)
    (he:VTerm (eval e v))(ht:at1 termHeightPR (eval t v)≠Z):
    at2 termTarget (eval t v) (pairN (eval o v) (pairN (eval e v) (eval n v)))=
      eval (termSourceGoal o t e (agreementContext o e n)) v := by
  let w:=push (eval t v) (push (pairN (eval o v) (pairN (eval e v) (eval n v))) Fin.elim0)
  let t':PR 2:=.proj 0
  let p:PR 2:=.proj 1
  let o':=sourceO p
  let e':=sourceE p
  let n':=sourceN p
  have hO:eval o' w=eval o v:=by
    unfold o' sourceO;rw [oneE,Equations.proj,fE];exact fstPair _ _
  have hE:eval e' w=eval e v:=by
    unfold e' sourceE;rw [oneE,oneE,Equations.proj,gE,fE];change F (G (pairN (eval o v) (pairN (eval e v) (eval n v))))=eval e v;rw [sndPair,fstPair]
  have hN:eval n' w=eval n v:=by
    unfold n' sourceN;rw [oneE,oneE,Equations.proj,gE,gE];change G (G (pairN (eval o v) (pairN (eval e v) (eval n v))))=eval n v;rw [sndPair,sndPair]
  have hT:eval t' w=eval t v:=by rw [Equations.proj];rfl
  have hg:eval (agreementContext o' e' n') w=eval (agreementContext o e n) v:=by
    unfold agreementContext
    rw [twoE,twoE,pairE,pairE,hO,hE,hN]
  have hu:VTerm (eval (canonT t) v):=by rw [canonTE];exact (canonTValid _).mpr ht
  have hu':VTerm (eval (canonT t') w):=by rw [canonTE,hT];exact (canonTValid _).mpr ht
  have hU:eval (canonT t') w=eval (canonT t) v:=by rw [canonTE,canonTE,hT]
  have hr:=termGraphCross o' t' e' (canonT t') o t e (canonT t) w v (hE.symm ▸ he) he hu' hu hO hT hE hU
  change eval (termSourceGoal o' t' e' (agreementContext o' e' n')) w=_
  unfold termSourceGoal
  simp only [mkImp,canonFE,imp,binModel,rawModel,hg,hr]
#print axioms termTargetRead
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
