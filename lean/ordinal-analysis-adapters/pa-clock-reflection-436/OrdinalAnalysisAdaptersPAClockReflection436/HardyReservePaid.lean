import OrdinalAnalysisAdaptersPAClockReflection436.HardyReserveEntry
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
namespace Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem mulMLeftMono (a b c:M)(h:a≤ₚb):mulM a c≤ₚmulM b c:=by
  have all:∀ j:M,mulM a c≤ₚmulM (a⊕ₚj) c:=by
    apply Model.induction (fun j:M=>mulM a c≤ₚmulM (a⊕ₚj) c) (by unfold mulM LEq;pra_matrix)
    · rw [addZ];exact leR _
    · intro i ih;rw [addS,mulMSucc];exact leTrans ih (leParts _ _)
  have q:=all (b⊖ₚa);rwa [invSub _ _ h] at q

theorem mulMRightMono (a b c:M)(h:b≤ₚc):mulM a b≤ₚmulM a c:=by
  have all:∀ j:M,mulM a b≤ₚmulM a (b⊕ₚj):=by
    apply Model.induction (fun j:M=>mulM a b≤ₚmulM a (b⊕ₚj)) (by unfold mulM LEq;pra_matrix)
    · rw [addZ];exact leR _
    · intro i ih;rw [addS,mulMRightSucc];exact leTrans ih (leParts _ _)
  have q:=all (c⊖ₚb);rwa [invSub _ _ h] at q

abbrev reserveGrowth (c:M):M:=pow3 (S (pow3 (mulM c (S c))⊕ₚc))
theorem reserveGrowthMono (a b:M)(h:a≤ₚb):reserveGrowth a≤ₚreserveGrowth b:=by
  have mq:=leTrans (mulMLeftMono a b (S a) h) (mulMRightMono b (S a) (S b) (leSucc h))
  exact pow3Mono _ _ (leSucc (leTrans (leAddRight (pow3Mono _ _ mq) a) (leAddLeft _ h)))

/-- The actual Hardy trace cannot skip its norm-bounded ω⁴ entry.
Once entered, the remaining literal terminal run pays the double growth. -/
theorem stackReserveGrowth (t s k:M)(hc:lit 4≤ₚG s)(dom:domainM (S k) (rankM s)=O)
    (reserve:lessM (omegaFourRank:M) (rankM s)=O)(term:F (runState t s)=Z):
    reserveGrowth (G s)≤ₚG (runState t s):=by
  obtain ⟨ht,rank,base⟩:=stateInitialEntry t (omegaFourRank:M) s k omegaFourValid (omegaFourNorm _ hc) dom reserve term
  let i:=stateEntry t (omegaFourRank:M) s
  let c:=G (runState i s)
  have eqTime:i⊕ₚ(t⊖ₚi)=t:=invSub _ _ ht
  have eqState:runState i s=powerRun (lit 4) (S Z) c:=by
    have q:=rankSingletonState (runState i s) (finiteExp (lit 4:M)) rank
    unfold powerRun;rw [copiesSucc,copiesZero,←q]
  have eqRun:runState t s=runState (t⊖ₚi) (powerRun (lit 4) (S Z) c):=by
    rw [←eqTime,runStateAdd,eqState,eqTime]
  have hc0:O≤ₚG s:=by
    have h4:S (S (S (S Z)))≤ₚG s:=hc
    change S Z≤ₚG s
    exact leTrans (leStep (S Z)) (leTrans (leStep (S (S Z))) (leTrans (leStep (S (S (S Z)))) h4))
  rw [eqRun] at term ⊢
  exact leTrans (reserveGrowthMono _ _ base) (omega4DoubleGrowth _ _ (leTrans hc0 base) term)

/-- A reserve at least ω^ω is more than sufficient; the numerical
comparison is justified by actual first crossing and subsequent paid trace. -/
theorem stackOmegaOmegaGrowth (t s k:M)(hc:lit 4≤ₚG s)(dom:domainM (S k) (rankM s)=O)
    (reserve:rankM s=omegaOmegaRank∨lessM (omegaOmegaRank:M) (rankM s)=O)(term:F (runState t s)=Z):reserveGrowth (G s)≤ₚG (runState t s):=by
  apply stackReserveGrowth t s k hc dom _ term
  rcases reserve with e|r
  · rw [e];exact omegaFourLtOmegaOmega
  · exact lessTrans _ _ _ omegaFourLtOmegaOmega r

/-- Paid reserve between parent and child: split the same supplied terminal
trace into a reserved prefix and the retained child stack. The exact
intermediate state is the child with its increased numerical parameter. -/
theorem stackReservePaidPrefix (t s child k:M)(hc:lit 4≤ₚG s)(dom:domainM (S k) (rankM s)=O)
    (reserve:rankM s=omegaOmegaRank∨lessM (omegaOmegaRank:M) (rankM s)=O)
    (term:F (runState t (withTail s child))=Z):
    let i:=stopTime t s
    let y:=G (runState i s)
    i≤ₚt∧F (runState i s)=Z∧runState i (withTail s child)=pairN child y∧
      runState t (withTail s child)=runState (t⊖ₚi) (pairN child y)∧reserveGrowth (G s)≤ₚy:=by
  dsimp only
  have split:=splitTerminal t s child term
  dsimp only at split
  have h:=stopTimeSpec t s
  have pr:=stopTimeTail t s child
  have eqRun:runState (stopTime t s) s=runState t s:=h.2.1
  have hs:=split.2.1
  refine ⟨split.1,hs,?_,?_,stackOmegaOmegaGrowth _ _ k hc dom reserve hs⟩
  · rw [pr,←eqRun];unfold withTail;rw [hs,appendZero]
  · rw [split.2.2,eqRun]

/-- A direct readiness inequality with the fixed syntactic weight B and
next index l bounded by the old current numerical value. -/
theorem reserveReadiness (c B l y:M)(_hc:O≤ₚc)(hB:B≤ₚc)(hl:l≤ₚc)(paid:reserveGrowth c≤ₚy):
    pow3 (S (pow3 (mulM B (S l))⊕ₚB))≤ₚy:=by
  have q:=leTrans (mulMLeftMono B c (S l) hB) (mulMRightMono c (S l) (S c) (leSucc hl))
  have e:=leTrans (leAddRight (pow3Mono _ _ q) B) (leAddLeft _ hB)
  exact leTrans (pow3Mono _ _ (leSucc e)) paid

#print axioms stackReserveGrowth
#print axioms stackOmegaOmegaGrowth
#print axioms stackReservePaidPrefix
#print axioms reserveReadiness
end Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
