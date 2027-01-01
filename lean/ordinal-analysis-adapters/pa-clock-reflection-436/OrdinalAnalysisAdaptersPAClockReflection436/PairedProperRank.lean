import OrdinalAnalysisAdaptersPAClockReflection436.PairedProperValid
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
namespace PALogic.Spec.PA.Signed.PairedProper
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.PairedIdentity
open PALogic.Spec.PA.Signed.NormalizedIdentity (normalM pendingM originalP replyP modeP original reply mode normalFields pendingFields viewM)
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
local notation "oneOrd" => consN (Z:M) Z
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

def tailPR :PR 1 :=
  let q:=originalP
  chooseZero modeP (triplePR (one pairedCountPR q))
    (inc (triplePR (one pairedCountPR (two pairedAdvancePR q replyP))))
def tail (s:M):M:=at1 tailPR s
def rankPR :PR 1:=rankExpr .zero tailPR
def rankM (s:M):M:=at1 rankPR s
theorem rankExact (s:M):rankM s=rank Z (tail s):=by unfold rankM rankPR rankExpr at1;rw [twoE,Equations.zero];rfl

theorem pairedCountRead (q:M):at1 pairedCountPR q=pairedCount q:=by
  unfold pairedCountPR pairedCount at1
  rw [oneE]
  rfl

theorem tailNormal (q:M):tail (normalM q)=triple (pairedCount q):=by
  unfold tail tailPR at1
  rw [chooseE]
  change cond (mode (normalM q)) _ _=_
  rw [(normalFields q).1,condZ,tripleExact,oneE]
  change triple (at1 pairedCountPR (original (normalM q)))=_
  rw [(normalFields q).2.1,pairedCountRead]
theorem tailPending (q i:M):tail (pendingM q i)=S (triple (pairedCount (pairedAdvance q i))):=by
  unfold tail tailPR at1
  rw [chooseE]
  change cond (mode (pendingM q i)) _ _=_
  rw [(pendingFields q i).1,condNZ (show (O:M)≠Z from Equations.nz _),incE,tripleExact,oneE,twoE]
  change S (triple (at1 pairedCountPR (pairedAdvance (original (pendingM q i)) (reply (pendingM q i)))))=_
  rw [(pendingFields q i).2.1,(pendingFields q i).2.2,pairedCountRead]

theorem countPositive (q:M)(h:pairedValid q):O≤ₚpairedCount q:=by
  rcases casesZS (pairedCount q) with z|⟨n,e⟩
  · exact False.elim (pairedCountPositive q h z)
  · rw [e];exact leSucc (leZ _)

theorem tripleOne : triple (O:M)=lit 3:=by change triple (S Z)=_;rw [tripleSucc];unfold triple;rw [addZ,addZ];rfl

theorem tailLarge (s:M)(h:Valid s):lit 3≤ₚtail s:=by
  rcases casesValid s h with ⟨q,hq,rfl⟩|⟨q,i,hq,t,rfl⟩
  · rw [tailNormal,←tripleOne];exact tripleMono (countPositive q hq.1)
  · rw [tailPending,←tripleOne];exact leTrans (tripleMono (countPositive _ (pairedStep q i hq.1).1)) (leStep _)

theorem rankValid (s:M):validM (rankM s)=O:=by rw [rankExact];exact SmallRank.rankValid _ _

def childTailPR : PR 2:=eqIf nextKindPR (constant 1) (constant 2) (one tailPR nextPayloadPR)
def childTail (s i:M):M:=at2 childTailPR s i
theorem childTailExact (s i:M):childTail s i=if nextKind s i=O then lit 2 else tail (nextPayload s i):=by
  unfold childTail childTailPR at2
  simp only [eqIfE',constE,oneE];rfl

def commonTailPR : PR 2:=
  let n:=one tailPR (.proj 0)
  eqIf (one first rulePR) (constant 4) (one pred (one pred n)) (one pred n)
def commonTail (s i:M):M:=at2 commonTailPR s i
theorem commonTailExact (s i:M):commonTail s i=if F (ruleM s i)=lit 4 then P (P (tail s)) else P (tail s):=by
  unfold commonTail commonTailPR at2
  simp only [eqIfE',constE,oneE,fE,predE,Equations.proj];rfl

def targetTailPR :PR 2:=
  let t:=one first rulePR
  eqIf t (constant 1) commonTailPR (eqIf t (constant 4) commonTailPR childTailPR)
def targetTail (s i:M):M:=at2 targetTailPR s i
theorem targetTailExact (s i:M):targetTail s i=if F (ruleM s i)=O∨F (ruleM s i)=lit 4 then commonTail s i else childTail s i:=by
  unfold targetTail targetTailPR at2
  simp only [eqIfE',constE,oneE,fE]
  change (if F (ruleM s i)=O then commonTail s i else if F (ruleM s i)=lit 4 then commonTail s i else childTail s i)=_
  by_cases a:F (ruleM s i)=O <;> by_cases b:F (ruleM s i)=lit 4 <;> simp [a,b]

/-- Every nonterminal pays one unit, except the resource existential,
which pays two. Binary children will be padded to the common finite
coordinate; no stronger ordinal arithmetic is needed. -/
theorem childRoom (s i:M)(h:Valid s)(live:Live s i):
    (if F (ruleM s i)=lit 4 then S (childTail s i) else childTail s i)<ₚtail s:=by
  rcases casesValid s h with ⟨q,hq,rfl⟩|⟨q,j,hq,t,rfl⟩
  · have nz: F (pairRule (G q) i)≠Z:=(liveNormal q i).mp live
    have step:=pairedStep q i hq.1
    have lt:=step.2.resolve_left nz
    have room:=tripleRoom lt
    have pos:=countPositive _ step.1
    have big:lit 6≤ₚtriple (pairedCount q):=by
      have le:lit 2≤ₚpairedCount q:=leTrans (leSucc pos) lt
      have b:=tripleMono le
      have eq:triple (lit 2:M)=lit 6:=by change triple (S (S Z))=_;rw [tripleSucc,tripleSucc];unfold triple;rw [addZ,addZ];rfl
      rw [eq] at b;exact b
    rw [ruleNormal,ite_eq_right nz,viewM,fstPair,childTailExact,tailNormal]
    by_cases kind:nextKind (normalM q) i=O
    · have k:=kind
      rw [nextKindNormal] at k
      have t:F (pairRule (G q) i)=lit 4∧i=Z:=by
        by_contra no;rw [ite_eq_right no] at k;exact Equations.nz _ k.symm
      rw [ite_eq_left kind,ite_eq_left t.1]
      exact leTrans (show S (lit 3:M)≤ₚlit 6 from leTrans (leStep _) (leStep _)) big
    · rw [ite_eq_right kind,nextPayloadNormal,ite_eq_right kind]
      by_cases t:F (pairRule (G q) i)=lit 2
      · rw [ite_eq_left t,tailPending,ite_eq_right (by rw [t];exact litNe 2 4 (by decide))]
        exact room
      · rw [ite_eq_right t]
        by_cases u:F (pairRule (G q) i)=lit 3
        · rw [ite_eq_left u,tailNormal,addMarkerCount,ite_eq_right (by rw [u];exact litNe 3 4 (by decide))]
          exact leTrans (leStep _) room
        · rw [ite_eq_right u,tailNormal]
          by_cases ex:F (pairRule (G q) i)=lit 4
          · rw [ite_eq_left ex];exact room
          · rw [ite_eq_right ex];exact leTrans (leStep _) room
  · rw [rulePending,viewM,fstPair,ite_eq_right (litNe 2 4 (by decide)),childTailExact,nextKindPending,
      ite_eq_right (show (Z:M)≠O from fun e=>Equations.nz _ e.symm),nextPayloadPending,tailNormal,tailPending]
    exact leR _

theorem targetRoom (s i:M)(h:Valid s)(live:Live s i):
    childTail s i≤ₚtargetTail s i ∧
    (if F (ruleM s i)=lit 4 then S (targetTail s i) else targetTail s i)<ₚtail s:=by
  have room:=childRoom s i h live
  rw [targetTailExact]
  by_cases ex:F (ruleM s i)=lit 4
  · rw [ite_eq_left ex] at room
    rw [ite_eq_left ex,ite_eq_left (Or.inr ex),commonTailExact,ite_eq_left ex]
    rcases casesZS (tail s) with z|⟨a,e⟩
    · rw [z] at room;exact False.elim (noSuccZ _ room)
    · rcases casesZS a with z|⟨b,f⟩
      · rw [e,z] at room
        exact False.elim (noSuccZ _ (lePred room))
      · rw [e,f,predS,predS]
        rw [e,f] at room
        exact ⟨lePred (lePred room),leR _⟩
  · rw [ite_eq_right ex] at room ⊢
    by_cases both:F (ruleM s i)=O
    · rw [ite_eq_left (Or.inl both),commonTailExact,ite_eq_right ex]
      rcases casesZS (tail s) with z|⟨a,e⟩
      · rw [z] at room;exact False.elim (noSuccZ _ room)
      · rw [e,predS];rw [e] at room;exact ⟨lePred room,leR _⟩
    · rw [ite_eq_right (fun e=>e.elim both ex)];exact ⟨leR _,room⟩

def receiptPR : PR 2:=
  let target:=eqIf (one first rulePR) (constant 4) (inc targetTailPR) targetTailPR
  NormalizedIdentity.at4Expr SmallRank.receiptPR .zero (one tailPR (.proj 0)) .zero target
def receiptM (s i:M):M:=at2 receiptPR s i
theorem receiptExact (s i:M):receiptM s i=SmallRank.receipt Z (tail s) Z
    (if F (ruleM s i)=lit 4 then S (targetTail s i) else targetTail s i):=by
  unfold receiptM receiptPR at2
  simp only [NormalizedIdentity.at4ExprExact,eqIfE',constE,oneE,incE,fE,Equations.zero,Equations.proj];rfl

theorem stepReceipt (s i k:M)(h:Valid s)(live:Live s i):
    ReceiptInfo (receiptM s i) (rankM s)
      (if F (ruleM s i)=lit 4 then appendM (appendM (rank Z (targetTail s i)) oneOrd) oneOrd
       else appendM (rank Z (targetTail s i)) oneOrd) k:=by
  have room:=(targetRoom s i h live).2
  rw [receiptExact,rankExact]
  by_cases e:F (ruleM s i)=lit 4
  · rw [ite_eq_left e,ite_eq_left e,rankFiniteSucc,rankFiniteSucc]
    exact SmallRank.receiptInfo _ _ _ _ _ (.inr ⟨rfl,by rwa [ite_eq_left e] at room⟩) (fun h=>False.elim (notLT _ h))
  · rw [ite_eq_right e,ite_eq_right e,rankFiniteSucc]
    exact SmallRank.receiptInfo _ _ _ _ _ (.inr ⟨rfl,by rwa [ite_eq_right e] at room⟩) (fun h=>False.elim (notLT _ h))

#print axioms targetRoom
#print axioms stepReceipt
end PALogic.Spec.PA.Signed.PairedProper
