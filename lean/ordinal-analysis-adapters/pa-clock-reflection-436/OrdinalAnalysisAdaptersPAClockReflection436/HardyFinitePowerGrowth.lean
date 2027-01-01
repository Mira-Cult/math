import OrdinalAnalysisAdaptersPAClockReflection436.HardyOmegaPairsGrowth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
namespace Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open Aperture.PRA.LiteralDiagonal.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
abbrev finiteExp (p:M):M:=copiesM p Z Z
abbrev powerRun (p k c:M):M:=pairN (copiesM k (finiteExp p) Z) c

/-- Exact finite exponent fundamental sequence: every positive finite
ordinal is a successor and its literal predecessor loses one zero entry. -/
theorem finiteExpStep (n:M):∀ p:M,succM (finiteExp (S p)) n=O∧fundM (finiteExp (S p)) n=finiteExp p:=by
  apply Model.induction (fun p:M=>succM (finiteExp (S p)) n=O∧fundM (finiteExp (S p)) n=finiteExp p) (by unfold succM fundM finiteExp;pra_matrix)
  · unfold finiteExp;rw [copiesSucc,copiesZero,succOneParam,fundOneParam];exact ⟨rfl,rfl⟩
  · intro p ih
    have nz:finiteExp (S p)≠Z:=by unfold finiteExp;rw [copiesSucc];exact Equations.nz _
    constructor
    · change succM (copiesM (S (S p)) Z Z) n=O
      rw [copiesSucc];unfold succM;rw [dataCons,ite_eq_right nz,fstPair];exact ih.1
    · change fundM (copiesM (S (S p)) Z Z) n=copiesM (S p) Z Z
      rw [copiesSucc,fundCons,ite_eq_right nz,ih.2,copiesSucc]

theorem omegaPowerRead (k c:M):powerRun (S Z) k c=omegaRun k c:=by unfold powerRun finiteExp omegaRun unitExp;rw [copiesSucc,copiesZero]

theorem powerExpand (p c:M):at1 movePR (powerRun (S p) (S Z) c)=powerRun p (S c) c:=by
  have nz:finiteExp (S p)≠Z:=by unfold finiteExp;rw [copiesSucc];exact Equations.nz _
  have step:=finiteExpStep c p
  unfold powerRun
  rw [copiesSucc,copiesZero,moveConsModel,ite_eq_right nz,step.1,step.2,ite_eq_right (show (O:M)≠Z from Equations.nz _)]

theorem powerTerminalExpand (t p c:M)(h:F (runState t (powerRun (S p) (S Z) c))=Z):
    ∃ j:M,t=S j∧F (runState j (powerRun p (S c) c))=Z∧runState t (powerRun (S p) (S Z) c)=runState j (powerRun p (S c) c):=by
  rcases casesZS t with z|⟨j,z⟩
  · rw [z,runStateZero,fstPair,copiesSucc] at h;exact False.elim (Equations.nz _ h)
  · refine ⟨j,z,?_,?_⟩
    · rw [z,runStateAfterMove,powerExpand] at h;exact h
    · rw [z,runStateAfterMove,powerExpand]

theorem powerAppend (p j k c:M):powerRun p (j⊕ₚk) c=withTail (powerRun p j c) (copiesM k (finiteExp p) Z):=by
  unfold powerRun;rw [withTailPair,appendCopiesSelf,addComm k j]

theorem powerPrefixHalts (t p m c j:M)(term:F (runState t (powerRun p m c))=Z)(hj:j≤ₚm):F (runState t (powerRun p j c))=Z:=by
  have e:j⊕ₚ(m⊖ₚj)=m:=invSub _ _ hj
  rw [←e,powerAppend] at term
  exact prefixHalts _ _ _ term

theorem powerSplit (t p j k c:M)(term:F (runState t (powerRun p (j⊕ₚk) c))=Z):
    let i:=stopTime t (powerRun p j c)
    let y:=G (runState t (powerRun p j c))
    F (runState t (powerRun p j c))=Z∧F (runState (t⊖ₚi) (powerRun p k y))=Z∧
    runState t (powerRun p (j⊕ₚk) c)=runState (t⊖ₚi) (powerRun p k y):=by
  rw [powerAppend] at term ⊢
  have s:=splitTerminal t (powerRun p j c) (copiesM k (finiteExp p) Z) term
  dsimp only at s ⊢
  exact ⟨prefixHalts _ _ _ term,by rw [s.2.2] at term;exact term,s.2.2⟩

theorem powerPrefixValueLe (t p m c j:M)(term:F (runState t (powerRun p m c))=Z)(hj:j≤ₚm):
    G (runState t (powerRun p j c))≤ₚG (runState t (powerRun p m c)):=by
  have e:j⊕ₚ(m⊖ₚj)=m:=invSub _ _ hj
  have term':F (runState t (powerRun p (j⊕ₚ(m⊖ₚj)) c))=Z:=by rwa [e]
  have s:=powerSplit t p j (m⊖ₚj) c term'
  dsimp only at s
  rw [e] at s
  rw [s.2.2]
  have g:=valueGe (t⊖ₚstopTime t (powerRun p j c)) (powerRun p (m⊖ₚj) (G (runState t (powerRun p j c))))
  rw [sndPair] at g;exact g

theorem mulMDoubleRight (a b:M):mulM a (b⊕ₚb)=mulM a b⊕ₚmulM a b:=by
  apply Model.induction (fun a:M=>mulM a (b⊕ₚb)=mulM a b⊕ₚmulM a b) (by unfold mulM;pra_matrix)
  · rw [mulMZero,mulMZero,addZ]
  · intro j ih;rw [mulMSucc,mulMSucc,ih]
    rw [addAssoc,addAssoc,←addAssoc b,addComm b (mulM j b),addAssoc,←addAssoc]

/-- First paid ω² run gives enough actual successor copies for two times
(c(c+1)+1). No ordinal comparison is used in this arithmetic estimate. -/
theorem omega2Enough (t c:M)(term:F (runState t (powerRun (lit 2) (S Z) c))=Z):
    S (mulM c (S c))⊕ₚS (mulM c (S c))≤ₚS (G (runState t (powerRun (lit 2) (S Z) c))):=by
  obtain ⟨j,_,term',eq⟩:=powerTerminalExpand t (S Z) c term
  have eqCount:S Z⊕ₚc=S c:=by rw [addSucc,addZero]
  have sp:=powerSplit j (S Z) (S Z) c c (by rwa [eqCount])
  dsimp only at sp
  rw [eqCount,←eq] at sp
  have oneTerm:=sp.1
  have restTerm:=sp.2.1
  have eqv:=sp.2.2
  rw [omegaPowerRead] at oneTerm
  have oneVal:=omegaOneValue _ _ oneTerm
  have rest:=omegaLinearValue (j⊖ₚstopTime j (powerRun (S Z) (S Z) c)) c (G (runState j (powerRun (S Z) (S Z) c))) (by rw [←omegaPowerRead];exact restTerm)
  rw [←omegaPowerRead] at oneVal
  rw [←omegaPowerRead,←eqv,oneVal] at rest
  have e:S (c⊕ₚS c)=S c⊕ₚS c:=by rw [addS,doubleSucc]
  rw [e,mulMDoubleRight] at rest
  rw [doubleSucc]
  apply leSucc
  have hlow:=leAddRight (leTrans (leSucc (leZ c)) (leParts' c (S c))) (mulM c (S c)⊕ₚmulM c (S c))
  rw [addSucc,addZero] at hlow
  exact leTrans hlow rest

/-- A supplied terminating ω² stack with base c executes c+1 paid ω
components; any available m pairs produce at least the literal 3^m. -/
theorem omega2PowBound (t c m:M)(hc:O≤ₚc)(hm:m⊕ₚm≤ₚS c)
    (term:F (runState t (powerRun (lit 2) (S Z) c))=Z):pow3 m≤ₚG (runState t (powerRun (lit 2) (S Z) c)):=by
  obtain ⟨j,_,term',eq⟩:=powerTerminalExpand t (S Z) c term
  have pre:=powerPrefixHalts j (S Z) (S c) c (m⊕ₚm) term' hm
  have mono:=powerPrefixValueLe j (S Z) (S c) c (m⊕ₚm) term' hm
  rw [←eq] at mono
  rw [omegaPowerRead] at pre mono
  exact leTrans (omegaPairsValue j m c hc pre) mono

#print axioms omega2Enough
#print axioms omega2PowBound
end Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
