import OrdinalAnalysisAdaptersPAClockReflection436.NormalizedMacroRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.NormalizedMacro
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.Signed.MacroPrefix
open PALogic.Spec.PA.Signed.MacroPrefix.RawFamily
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
local notation "oneOrd"=>consN (Z:M) Z
def tagM (f:RawFamily)(s i:M):M:=F (ruleM f s i)
theorem normalTag (f:RawFamily)(p r i:M):tagM f (normalM p r) i=if f.tagM p i=lit 8 then lit 2 else f.tagM p i:=by
  unfold tagM;rw [ruleNormal]
  by_cases d:f.tagM p i=lit 8
  · rw [ite_eq_left d,ite_eq_left d,NormalizedIdentity.viewM,fstPair]
  · rw [ite_eq_right d,ite_eq_right d]
    by_cases e:f.tagM p i=lit 4∧i=Z
    · rw [ite_eq_left e,NormalizedIdentity.viewM,fstPair];exact e.1.symm
    · rw [ite_eq_right e];rfl
theorem pendingTag (f:RawFamily)(p r i j:M):tagM f (pendingM p r i) j=lit 2:=by unfold tagM;rw [rulePending,NormalizedIdentity.viewM,fstPair]

/-- Exact ordinal of the proper immediate premise after the optional
finite-padding Acc node. Conjunction siblings use parent−1; existential
siblings use parent−2, preserving both units of principal R debt. -/
def commonTailPR (f:RawFamily):PR 2:=
  let tag:=one first (rulePR f)
  let tail:=one (tailPR f) (.proj 0)
  eqIf tag (constant 1) (one pred tail) (eqIf tag (constant 4) (one pred (one pred tail)) (childTailPR f))
def commonTail (f:RawFamily)(s i:M):M:=at2 (commonTailPR f) s i
theorem commonTailExact (f:RawFamily)(s i:M):commonTail f s i=if tagM f s i=lit 1 then P (tailM f s) else
    if tagM f s i=lit 4 then P (P (tailM f s)) else childTail f s i:=by
  unfold commonTail commonTailPR at2
  simp only [eqIfE',oneE,constE,fE,predE,Equations.proj];rfl
def equalRankPR (f:RawFamily):PR 2:=rankExpr .zero (commonTailPR f)
def equalRank (f:RawFamily)(s i:M):M:=at2 (equalRankPR f) s i
theorem equalRankExact (f:RawFamily)(s i:M):equalRank f s i=SmallRank.rank Z (commonTail f s i):=by unfold equalRank equalRankPR rankExpr at2;rw [twoE,Equations.zero];rfl

/-- Each selected raw child can be padded to the common actual
numeric tail. Both parent-step debt and child rank identities are
proved before the proper Acc wrapper is inserted. -/
theorem equalCoordinates (f:RawFamily)(L:Law f M)(s i:M)(h:Valid f s)
    (tag:tagM f s i=lit 1∨tagM f s i=lit 4):
    childTail f s i≤ₚcommonTail f s i∧
    (if tagM f s i=lit 4 then appendM (appendM (equalRank f s i) oneOrd) oneOrd=rankM f s
      else appendM (equalRank f s i) oneOrd=rankM f s):=by
  rcases casesValid f s h with ⟨p,r,hp,hm,rfl⟩|⟨p,r,j,hp,hm,t,rfl⟩
  · have nt:f.tagM p i≠lit 8:=by
      intro e;rw [normalTag,ite_eq_left e] at tag
      rcases tag with a|a
      · exact litNe 2 1 (by decide) a
      · exact litNe 2 4 (by decide) a
    have eq:tagM f (normalM p r) i=f.tagM p i:=by rw [normalTag,ite_eq_right nt]
    have hbig:=L.countRoom p hp
    obtain ⟨a,ha⟩:∃ a,f.countM p=S a:=by
      rcases casesZS (f.countM p) with z|z
      · rw [z] at hbig;exact False.elim (noSuccZ _ hbig)
      · exact z
    have tail:triple (f.countM p)=S (S (S (triple a))):=by rw [ha,tripleSucc]
    have room:=tripleRoom (rawChildCountStrict f L p i hp)
    rw [tail] at room
    have small:triple (rawChildCount f p i)≤ₚS (triple a):=lePred (lePred room)
    have resSmall:(lit 2:M)≤ₚS (triple a):=by
      rw [ha] at hbig
      have aPos:(O:M)≤ₚa:=lePred hbig
      have t:=tripleMono aPos
      have e:triple (O:M)=lit 3:=by change triple (S Z)=_;rw [tripleSucc];unfold triple;rw [addZ,addZ];rfl
      rw [e] at t
      exact leTrans (macroLitLe 2 3 (by decide)) (leTrans t (leStep _))
    rw [childTailNormal,ite_eq_right nt,commonTailExact,eq,tailNormal,tail]
    have result:(if f.tagM p i=lit 4∧i=Z then lit 2 else triple (rawChildCount f p i))≤ₚS (triple a):=by split;exact resSmall;exact small
    refine ⟨?_,?_⟩
    · by_cases f1:f.tagM p i=lit 1
      · rw [ite_eq_left f1,predS];exact leTrans result (leStep _)
      · rw [ite_eq_right f1]
        have f4:f.tagM p i=lit 4:=(eq ▸ tag).resolve_left f1
        rw [ite_eq_left f4,predS,predS];exact result
    · rw [equalRankExact,commonTailExact,eq,tailNormal,tail,rankExact,tailNormal,tail]
      by_cases f4:f.tagM p i=lit 4
      · rw [ite_eq_left f4,ite_eq_right (fun e=>litNe 1 4 (by decide) (e.symm.trans f4)),ite_eq_left f4,predS,predS,rankFiniteSucc,rankFiniteSucc]
      · have f1:f.tagM p i=lit 1:=(eq ▸ tag).resolve_right f4
        rw [ite_eq_right f4,ite_eq_left f1,predS,rankFiniteSucc]
  · rw [pendingTag] at tag
    rcases tag with e|e
    · exact False.elim (litNe 2 1 (by decide) e)
    · exact False.elim (litNe 2 4 (by decide) e)

theorem padBound (f:RawFamily)(L:Law f M)(s i:M)(h:Valid f s):childTail f s i≤ₚcommonTail f s i:=by
  by_cases t:tagM f s i=lit 1∨tagM f s i=lit 4
  · exact (equalCoordinates f L s i h t).1
  · rw [commonTailExact,ite_eq_right (fun e=>t (.inl e)),ite_eq_right (fun e=>t (.inr e))];exact leR _

/-- The actual parent receipt is identity exactly after a paid
binary-padding step. All other finite tails use the original SmallRank
receipt constructors to the selected child with one unit debt. -/
def receiptPR (f:RawFamily):PR 2:=
  let tag:=one first (rulePR f)
  let id:=one identityPR (one (rankPR f) (.proj 0))
  let step:=NormalizedIdentity.at4Expr SmallRank.receiptPR .zero (one (tailPR f) (.proj 0)) .zero (childTailPR f)
  eqIf tag (constant 1) id (eqIf tag (constant 4) id step)
def receiptM (f:RawFamily)(s i:M):M:=at2 (receiptPR f) s i
theorem receiptExact (f:RawFamily)(s i:M):receiptM f s i=if tagM f s i=lit 1∨tagM f s i=lit 4 then identityReceipt (rankM f s)
    else SmallRank.receipt Z (tailM f s) Z (childTail f s i):=by
  unfold receiptM receiptPR at2
  simp only [eqIfE',oneE,constE,fE,Equations.proj,NormalizedIdentity.at4ExprExact,Equations.zero]
  change (if tagM f s i=lit 1 then _ else if tagM f s i=lit 4 then _ else _)=_
  by_cases a:tagM f s i=lit 1 <;> by_cases b:tagM f s i=lit 4 <;> simp [a,b] <;> rfl

theorem stepReceipt (f:RawFamily)(L:Law f M)(s i k:M)(h:Valid f s):
    ReceiptInfo (receiptM f s i) (rankM f s)
      (if tagM f s i=lit 4 then appendM (appendM (equalRank f s i) oneOrd) oneOrd else appendM (equalRank f s i) oneOrd) k:=by
  rw [receiptExact]
  by_cases t:tagM f s i=lit 1∨tagM f s i=lit 4
  · rw [ite_eq_left t]
    have eq:=(equalCoordinates f L s i h t).2
    have z:=identityInfo (rankM f s) (by rw [rankExact];exact SmallRank.rankValid _ _)
    have rr:ReceiptInfo (identityReceipt (rankM f s)) (rankM f s) (rankM f s) k:=⟨z.1,z.2.1,z.2.2.1,z.2.2.2 ▸ leZ _⟩
    by_cases q:tagM f s i=lit 4
    · rw [ite_eq_left q] at eq ⊢;rw [eq];exact rr
    · rw [ite_eq_right q] at eq ⊢;rw [eq];exact rr
  · rw [ite_eq_right t,ite_eq_right (fun e=>t (.inr e)),equalRankExact,commonTailExact,
      ite_eq_right (fun e=>t (.inl e)),ite_eq_right (fun e=>t (.inr e)),rankExact,rankFiniteSucc]
    exact receiptInfo _ _ _ _ _ (.inr ⟨rfl,rawTailStrict f L s i h⟩) (fun e=>False.elim (notLT _ e))

#print axioms equalCoordinates
#print axioms stepReceipt
end PALogic.Spec.PA.Signed.NormalizedMacro
