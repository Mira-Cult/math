import OrdinalAnalysisAdaptersPAClockReflection436.HardyFinitePowerGrowth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
namespace Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open Aperture.PRA.LiteralDiagonal.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

/-- An actual terminating higher finite power trace contains two complete
lower-power traces, with exact intermediate value and a second terminal
value bounded by that of the supplied original receipt. -/
theorem twoPowerReceipts (t p c:M)(hc:O≤ₚc)(term:F (runState t (powerRun (S p) (S Z) c))=Z):
    ∃ j k:M,let y:=G (runState j (powerRun p (S Z) c))
      F (runState j (powerRun p (S Z) c))=Z∧
      F (runState k (powerRun p (S Z) y))=Z∧
      c≤ₚy∧G (runState k (powerRun p (S Z) y))≤ₚG (runState t (powerRun (S p) (S Z) c)):=by
  obtain ⟨j,_,term',eq⟩:=powerTerminalExpand t p c term
  have htwo:S Z⊕ₚS Z≤ₚS c:=by change S Z≤ₚc at hc;rw [addS,addZ];exact leSucc hc
  have pre:=powerPrefixHalts j p (S c) c (S Z⊕ₚS Z) term' htwo
  have mono:=powerPrefixValueLe j p (S c) c (S Z⊕ₚS Z) term' htwo
  have sp:=powerSplit j p (S Z) (S Z) c pre
  dsimp only at sp
  refine ⟨j,j⊖ₚstopTime j (powerRun p (S Z) c),sp.1,sp.2.1,?_,?_⟩
  · have v:=valueGe j (powerRun p (S Z) c);rw [sndPair] at v;exact v
  · rw [←sp.2.2,eq];exact mono

theorem mulMRightSucc (a b:M):mulM a (S b)=mulM a b⊕ₚa:=modelMulRightSucc _ _
theorem mulMSuccGe (a:M):a≤ₚmulM a (S a):=by rw [mulMRightSucc];exact leParts' _ _

/-- A real terminating ω³ receipt gives an exponential in the square
of its starting value: 3^(c(c+1)+1). -/
theorem omega3Growth (t c:M)(hc:O≤ₚc)(term:F (runState t (powerRun (lit 3) (S Z) c))=Z):
    pow3 (S (mulM c (S c)))≤ₚG (runState t (powerRun (lit 3) (S Z) c)):=by
  obtain ⟨j,k,first,second,ge,mono⟩:=twoPowerReceipts t (lit 2) c hc term
  let y:=G (runState j (powerRun (lit 2) (S Z) c))
  have enough:=omega2Enough j c first
  have hc':O≤ₚy:=leTrans hc ge
  exact leTrans (omega2PowBound k y (S (mulM c (S c))) hc' enough second) mono

/-- A real terminating ω⁴ receipt pays enough value for the required
double-exponential readiness: 3^(3^(c(c+1))+c+1). -/
theorem omega4DoubleGrowth (t c:M)(hc:O≤ₚc)(term:F (runState t (powerRun (lit 4) (S Z) c))=Z):
    pow3 (S (pow3 (mulM c (S c))⊕ₚc))≤ₚG (runState t (powerRun (lit 4) (S Z) c)):=by
  obtain ⟨j,k,first,second,ge,mono⟩:=twoPowerReceipts t (lit 3) c hc term
  let y:=G (runState j (powerRun (lit 3) (S Z) c))
  let q:=mulM c (S c)
  let p:=pow3 q
  have firstGrowth:pow3 (S q)≤ₚy:=omega3Growth j c hc first
  have secondGrowth:=omega3Growth k y (leTrans hc ge) second
  have cp:S c≤ₚp:=leTrans (leSucc (mulMSuccGe c)) (pow3Ge q)
  have e:S (p⊕ₚc)≤ₚp⊕ₚp:=by rw [←addS];exact leAddLeft p cp
  have p2:p⊕ₚp≤ₚy:=by
    have f:=firstGrowth
    rw [pow3Succ] at f
    exact leTrans (leParts _ _) f
  have expBound:S (p⊕ₚc)≤ₚS (mulM y (S y)):=leTrans (leTrans e p2) (leTrans (mulMSuccGe y) (leStep _))
  exact leTrans (pow3Mono _ _ expBound) (leTrans secondGrowth mono)

#print axioms omega3Growth
#print axioms omega4DoubleGrowth
end Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
