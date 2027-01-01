import OrdinalAnalysisAdaptersPAClockReflection436.HardyReservePaid
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA.LiteralDiagonal.StepDown
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

abbrev inflationExponent (b:M):M:=consN b Z
abbrev inflationRank (b:M):M:=consN (inflationExponent b) Z
abbrev inflationLimit (b:M):M:=consN (appendM (inflationExponent b) (consN Z Z)) Z
abbrev inflationReserve (b c:M):M:=pairN (copiesM c (inflationExponent b) Z) c
abbrev inflationChild (b:M):M:=consN (inflationExponent b) Z

theorem inflationExpand (s b:M)(hr:rankM s=inflationLimit b):
    at1 movePR s=withTail (inflationReserve b (G s)) (inflationChild b):=by
  let a:=inflationExponent b
  have state:=rankSingletonState s (appendM a (consN Z Z)) hr
  have nz:appendM a (consN Z Z)≠Z:=appendNonempty _ _ (Equations.nz _)
  have oneNZ:consN (Z:M) Z≠Z:=Equations.nz _
  have step:at1 movePR (pairN (consN (appendM a (consN Z Z)) Z) (G s))=pairN (copiesM (S (G s)) a Z) (G s):=by
    rw [moveConsModel,ite_eq_right nz,succAppend a _ _ oneNZ,succOneParam,ite_eq_right (show (O:M)≠Z from Equations.nz _),fundAppend a _ _ oneNZ,fundOneParam,appendRightZero]
  nth_rewrite 1 [state]
  rw [step]
  unfold inflationReserve inflationChild
  rw [withTailPair,copiesSnoc]

theorem positiveOneBelow (b:M)(h:b≠Z):b=unitExp∨lessM (unitExp:M) b=O:=by
  obtain ⟨a,r,e⟩:=(splitWord b).resolve_left h
  rw [e]
  by_cases az:a=Z
  · rw [az]
    by_cases rz:r=Z
    · exact .inl (by rw [rz])
    · exact .inr (by unfold unitExp;rw [lessCons,ite_eq_left rfl];exact lessZeroLeft _ rz)
  · exact .inr (headLower _ _ _ _ (lessZeroLeft _ az))

theorem inflationReserveRank (b c:M)(hb:b≠Z)(hc:c≠Z):
    rankM (inflationReserve b c)=omegaOmegaRank∨lessM (omegaOmegaRank:M) (rankM (inflationReserve b c))=O:=by
  have r:rankM (inflationReserve b c)=copiesM c (inflationExponent b) Z:=by
    unfold inflationReserve;rw [rankPair,reverseCopies,reverseZero,appendZero]
  rw [r]
  rcases casesZS c with z|⟨j,z⟩
  · exact False.elim (hc z)
  · rw [z,copiesSucc]
    rcases positiveOneBelow b hb with eq|lt
    · rw [eq]
      by_cases jz:j=Z
      · exact .inl (by rw [jz,copiesZero])
      · apply Or.inr
        unfold omegaOmegaRank inflationExponent
        rw [lessCons,ite_eq_left rfl]
        apply lessZeroLeft
        rcases casesZS j with zj|⟨v,zj⟩
        · exact False.elim (jz zj)
        · rw [zj,copiesSucc];exact Equations.nz _
    · exact .inr (headLower _ _ _ _ (headLower _ _ _ _ lt))

theorem inflationReserveDomain (s b k:M)(hr:rankM s=inflationLimit b)(dom:domainM (S k) (rankM s)=O):
    domainM (S k) (rankM (inflationReserve b (G s)))=O:=by
  have live:F s≠Z:=rankNonzeroToStack s (by rw [hr];exact Equations.nz _)
  have d:domainM (S k) (rankM (at1 movePR s))=O:=(rankMoveD k s live dom).1
  rw [inflationExpand s b hr,rankExact,withTail,fstPair,reverseAppend] at d
  rw [rankExact]
  exact (appendDomainParts _ _ _ d).2

/-- The requested physical payment time is a literal primitive-recursive
function of the supplied remaining receipt, current state, and child rank. -/
def inflationTicksPR : PR 3:=
  let t:=PR.proj (0:Fin 3)
  let s:=PR.proj (1:Fin 3)
  let b:=PR.proj (2:Fin 3)
  let c:=one second s
  let a:=inc (pair b .zero)
  let reserve:=pair (three copiesPR c a .zero) c
  inc (two stopTimePR (one pred t) reserve)
def inflationTicks (t s b:M):M:=at3 inflationTicksPR t s b

theorem inflationTicksRead (t s b:M):inflationTicks t s b=S (stopTime (P t) (inflationReserve b (G s))) :=by
  unfold inflationTicks inflationTicksPR at3 inflationReserve inflationExponent copiesM
  simp only [incE,twoE,threeE,oneE,predE,pairE,Equations.proj,gE,Equations.zero]
  rfl

/-- Exactly the expanded limit is physically traversed, the extra c
copies are paid in a prefix of the same terminal run, and the one retained
child copy receives the increased value. -/
theorem inflationPaid (t s b k:M)(hb:b≠Z)(hc:lit 4≤ₚG s)
    (hr:rankM s=inflationLimit b)(dom:domainM (S k) (rankM s)=O)(term:F (runState t s)=Z):
    inflationTicks t s b≤ₚt∧rankM (runState (inflationTicks t s b) s)=inflationRank b∧
      reserveGrowth (G s)≤ₚG (runState (inflationTicks t s b) s):=by
  have live:F s≠Z:=rankNonzeroToStack s (by rw [hr];exact Equations.nz _)
  rcases casesZS t with z|⟨j,z⟩
  · rw [z,runStateZero] at term;exact False.elim (live term)
  · have term':F (runState j (withTail (inflationReserve b (G s)) (inflationChild b)))=Z:=by
      rwa [z,runStateAfterMove,inflationExpand s b hr] at term
    have h4:lit 4≤ₚG (inflationReserve b (G s)):=by rw [sndPair];exact hc
    have hcn:G s≠Z:=by intro e;rw [e] at hc;exact noSuccZ _ hc
    have d:=inflationReserveDomain s b k hr dom
    have res:=inflationReserveRank b (G s) hb hcn
    have paid:=stackReservePaidPrefix j (inflationReserve b (G s)) (inflationChild b) k h4 d res term'
    dsimp only at paid
    rw [inflationTicksRead,z,predS,runStateAfterMove,inflationExpand s b hr,paid.2.2.1]
    refine ⟨leSucc paid.1,?_,?_⟩
    · unfold inflationChild inflationRank;rw [rankPair,reverseCons,reverseZero,appendZero]
    · rw [sndPair]
      have q:=paid.2.2.2.2
      rwa [sndPair] at q

/-- Actual two-step physical selector: first hit the inflated limit using
the original step receipt, then pay the reserved copies and retain the
one child. It is bounded by the same original supplied terminal trace. -/
def inflationReceiptTicksPR : PR 4:=
  let t:=PR.proj (0:Fin 4)
  let s:=PR.proj (1:Fin 4)
  let p:=PR.proj (2:Fin 4)
  let b:=PR.proj (3:Fin 4)
  let i:=three stackHitPR t s p
  add i (three inflationTicksPR (Aperture.Code.sub t i) (two runStatePR i s) b)
def inflationReceiptTicks (t s p b:M):M:=eval inflationReceiptTicksPR (push t (push s (push p (push b Fin.elim0))))
theorem inflationReceiptTicksRead (t s p b:M):inflationReceiptTicks t s p b=stackHit t s p⊕ₚinflationTicks (t⊖ₚstackHit t s p) (runState (stackHit t s p) s) b:=by
  unfold inflationReceiptTicks inflationReceiptTicksPR
  simp only [addE,subE,threeE,twoE,Equations.proj]
  rfl

theorem inflationReceiptPaid (t s p b k:M)(hb:b≠Z)(hc:lit 4≤ₚG s)
    (hp:stepAccept p)(top:topM p=rankM s)(base:baseM p≤ₚG s)
    (bottom:bottomM p=inflationLimit b)(dom:domainM (S k) (rankM s)=O)(term:F (runState t s)=Z):
    inflationReceiptTicks t s p b≤ₚt∧rankM (runState (inflationReceiptTicks t s p b) s)=inflationRank b∧
      reserveGrowth (G s)≤ₚG (runState (inflationReceiptTicks t s p b) s):=by
  have h:=stackReceiptReach t s p hp top base term
  let i:=stackHit t s p
  let u:=runState i s
  have htime:i⊕ₚ(t⊖ₚi)=t:=invSub _ _ h.1
  have hr:rankM u=inflationLimit b:=h.2.trans bottom
  have hterm:F (runState (t⊖ₚi) u)=Z:=by unfold u;rw [←runStateAdd,htime];exact term
  have hc':lit 4≤ₚG u:=leTrans hc (valueGe _ _)
  have paid:=inflationPaid (t⊖ₚi) u b k hb hc' hr (runStateDomain k s dom i) hterm
  rw [inflationReceiptTicksRead,runStateAdd]
  change i⊕ₚinflationTicks (t⊖ₚi) u b≤ₚt∧_∧_
  have bound:=leAddLeft i paid.1
  rw [htime] at bound
  refine ⟨bound,paid.2.1,?_⟩
  exact leTrans (reserveGrowthMono _ _ (valueGe _ _)) paid.2.2

#print axioms inflationExpand
#print axioms inflationPaid
#print axioms inflationReceiptPaid
end Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
