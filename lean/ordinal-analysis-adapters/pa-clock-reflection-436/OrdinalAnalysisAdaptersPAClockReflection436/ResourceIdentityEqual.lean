import OrdinalAnalysisAdaptersPAClockReflection436.ResourceIdentityDebt
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.ResourceIdentity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.NormalizedIdentity
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
local notation "oneOrd" => consN (Z:M) Z
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

/-- Raw finite rank coordinate of the ordinary child at conjunction or existential. -/
def childTailPR :PR 2:=eqIf nextKindPR (constant 1) (constant 2)
  (triplePR (one Identity.countPR (two Identity.nextPR (one originalP (.proj 0)) (.proj 1))))
def childTail (s i:M):M:=at2 childTailPR s i
theorem childTailExact (s i:M):childTail s i=if nextKind s i=O then lit 2 else triple (Identity.countM (Identity.nextM (original s) i)):=by
  unfold childTail childTailPR at2
  simp only [eqIfE',constE,tripleExact,oneE,twoE,Equations.proj];rfl

def commonTailPR :PR 2:=
  let n:=triplePR (one Identity.countPR (one originalP (.proj 0)))
  eqIf (one first ResourceIdentity.rulePR) (constant 4) (one pred (one pred n)) (one pred n)
def commonTail (s i:M):M:=at2 commonTailPR s i
theorem commonTailExact (s i:M):commonTail s i=if F (ResourceIdentity.ruleM s i)=lit 4 then P (P (triple (Identity.countM (original s))))
    else P (triple (Identity.countM (original s))):=by
  unfold commonTail commonTailPR at2
  simp only [eqIfE',constE,oneE,fE,predE,tripleExact,Equations.proj];rfl

def equalRankPR :PR 2:=
  let tag:=one first ResourceIdentity.rulePR
  let r:=rankExpr .zero commonTailPR
  eqIf tag (constant 1) r (eqIf tag (constant 4) r nextRankPR)
def equalRank (s i:M):M:=at2 equalRankPR s i
theorem equalRankExact (s i:M):equalRank s i=if F (ResourceIdentity.ruleM s i)=lit 1 ∨ F (ResourceIdentity.ruleM s i)=lit 4 then rank Z (commonTail s i) else nextRank s i:=by
  unfold equalRank equalRankPR at2
  simp only [eqIfE',constE,oneE,fE,rankExpr,twoE,Equations.zero]
  change (if F (ResourceIdentity.ruleM s i)=lit 1 then _ else if F (ResourceIdentity.ruleM s i)=lit 4 then _ else _)=_
  by_cases a:F (ResourceIdentity.ruleM s i)=lit 1 <;> by_cases b:F (ResourceIdentity.ruleM s i)=lit 4 <;> simp [a,b] <;> rfl

/-- Both selected children of a binary rule have one common rank, via
finite padding in the caller. The old child rank is strictly below that
common coordinate, or equal; the same exact finite padding law suffices. -/
theorem equalCoordinates (s i:M)(h:Valid s)(live:NormalizedIdentity.Live s i)
    (tag:F (ResourceIdentity.ruleM s i)=lit 1∨F (ResourceIdentity.ruleM s i)=lit 4):
    nextRank s i=rank Z (childTail s i)∧childTail s i≤ₚcommonTail s i∧
    (if F (ResourceIdentity.ruleM s i)=lit 4 then
       appendM (appendM (equalRank s i) oneOrd) oneOrd=NormalizedIdentity.rankM s
     else appendM (equalRank s i) oneOrd=NormalizedIdentity.rankM s):=by
  rcases NormalizedIdentity.casesValid s h.1 with ⟨p,hp,rfl⟩|⟨p,j,hp,t,rfl⟩
  · have nz:F (Identity.ruleM p i)≠Z:=(NormalizedIdentity.liveNormal p i).mp live
    have next:=Identity.identityStepAdmitted p i hp nz
    have lt:=next.2
    have room:=tripleRoom lt
    have pos:=Identity.identityCountPositive _ hp
    have shape: ∃ a,Identity.countM p=S a:=by
      rcases casesZS (Identity.countM p) with z|z
      · contradiction
      · exact z
    obtain ⟨a,ea⟩:=shape
    have tail:triple (Identity.countM p)=S (S (S (triple a))):=by rw [ea,tripleSucc]
    have eq:=equalRankExact (normalM p) i
    rw [ite_eq_left tag] at eq
    rw [nextRankExact,childTailExact,commonTailExact,(normalFields p).2.1,eq,rankNormal,scaledRankExact,tail]
    simp only [predS,rankFiniteSucc]
    rcases kindCases _ _ h with zero|one
    · have no:nextKind (normalM p) i≠O:=by rw [zero];exact fun e=>Equations.nz _ e.symm
      rw [ite_eq_right no,ite_eq_right no]
      rw [ruleExact,ite_eq_right no,NormalizedIdentity.ruleNormal,viewM,fstPair] at tag
      have nt:F (Identity.ruleM p i)≠lit 2:=by rcases tag with t|t <;> rw [t] <;> first | exact litNe 1 2 (by decide) | exact litNe 4 2 (by decide)
      rw [identityChildRank _ _ h zero,nextNormal,ite_eq_right nt,rankNormal,scaledRankExact]
      refine ⟨rfl,?_,?_⟩
      · rw [tail] at room
        have small:triple (Identity.countM (Identity.nextM p i))≤ₚS (triple a):=by
          apply lePred
          exact lePred room
        by_cases t:F (ResourceIdentity.ruleM (normalM p) i)=lit 4
        · rw [ite_eq_left t];exact small
        · rw [ite_eq_right t];exact leTrans small (leStep _)
      · by_cases t:F (ResourceIdentity.ruleM (normalM p) i)=lit 4 <;> simp [t,rankFiniteSucc,commonTailExact,(normalFields p).2.1,tail,predS]
    · have rt:F (ResourceIdentity.ruleM (normalM p) i)=lit 4:=by rw [ruleExact,ite_eq_left one,viewM,fstPair]
      rw [ite_eq_left one,ite_eq_left one,resourceRankExact,ite_eq_left rt,ite_eq_left rt]
      refine ⟨rfl,?_,?_⟩
      · have ppos:=Identity.identityCountPositive _ next.1
        have mid:(O:M)≤ₚIdentity.countM (Identity.nextM p i):=by
          rcases casesZS (Identity.countM (Identity.nextM p i)) with z|⟨b,z⟩
          · contradiction
          · rw [z];exact leSucc (leZ _)
        have pbig:(lit 2:M)≤ₚIdentity.countM p:=leTrans (leSucc mid) lt
        rw [ea] at pbig
        have aa:(O:M)≤ₚa:=lePred pbig
        have b:=tripleMono aa
        have cube:triple (O:M)=lit 3:=by change triple (S Z)=_;rw [tripleSucc];unfold triple;rw [addZ,addZ];rfl
        rw [cube] at b
        exact leTrans (leStep _) (leTrans b (leStep _))
      · rw [commonTailExact,(normalFields p).2.1,tail,ite_eq_left rt,predS,predS]
  · have no:nextKind (pendingM p j) i≠O:=by rw [nextKindPending];exact fun e=>Equations.nz _ e.symm
    rw [ruleExact,ite_eq_right no,NormalizedIdentity.rulePending,viewM,fstPair] at tag
    rcases tag with t|t
    · exact False.elim (litNe 2 1 (by decide) t)
    · exact False.elim (litNe 2 4 (by decide) t)

/-- Equalized binary children use the original identity receipt from the
parent to the exact debt-padded child. Other rules retain their previous receipt. -/
def equalReceiptPR :PR 2:=
  let tag:=one first ResourceIdentity.rulePR
  let id:=one identityPR (one NormalizedIdentity.rankPR (.proj 0))
  eqIf tag (constant 1) id (eqIf tag (constant 4) id debtReceiptPR)
def equalReceipt (s i:M):M:=at2 equalReceiptPR s i
theorem equalReceiptExact (s i:M):equalReceipt s i=if F (ResourceIdentity.ruleM s i)=lit 1∨F (ResourceIdentity.ruleM s i)=lit 4 then
    identityReceipt (NormalizedIdentity.rankM s) else debtReceipt s i:=by
  unfold equalReceipt equalReceiptPR at2
  simp only [eqIfE',oneE,constE,fE,Equations.proj]
  change (if F (ResourceIdentity.ruleM s i)=lit 1 then _ else if F (ResourceIdentity.ruleM s i)=lit 4 then _ else _)=_
  by_cases a:F (ResourceIdentity.ruleM s i)=lit 1 <;> by_cases b:F (ResourceIdentity.ruleM s i)=lit 4 <;> simp [a,b] <;> rfl

theorem equalStepReceipt (s i k:M)(h:Valid s)(live:NormalizedIdentity.Live s i):
    ReceiptInfo (equalReceipt s i) (NormalizedIdentity.rankM s)
      (if F (ResourceIdentity.ruleM s i)=lit 4 then appendM (appendM (equalRank s i) oneOrd) oneOrd
       else appendM (equalRank s i) oneOrd) k:=by
  rw [equalReceiptExact]
  by_cases t:F (ResourceIdentity.ruleM s i)=lit 1∨F (ResourceIdentity.ruleM s i)=lit 4
  · rw [ite_eq_left t]
    have eq:=(equalCoordinates s i h live t).2.2
    have z:=identityInfo (NormalizedIdentity.rankM s) (NormalizedIdentity.rankValid _ h.1)
    have rr:ReceiptInfo (identityReceipt (NormalizedIdentity.rankM s)) (NormalizedIdentity.rankM s) (NormalizedIdentity.rankM s) k:=⟨z.1,z.2.1,z.2.2.1,z.2.2.2 ▸ leZ _⟩
    by_cases q:F (ResourceIdentity.ruleM s i)=lit 4
    · rw [ite_eq_left q] at eq ⊢;rw [eq];exact rr
    · rw [ite_eq_right q] at eq ⊢;rw [eq];exact rr
  · rw [ite_eq_right t,equalRankExact,ite_eq_right t]
    exact stepDebtReceipt _ _ _ h live

#print axioms equalCoordinates
#print axioms equalStepReceipt
end PALogic.Spec.PA.Signed.ResourceIdentity
