import OrdinalAnalysisAdaptersPAClockReflection436.DynamicFundReach
import OrdinalAnalysisAdaptersPAClockReflection436.VariableBaseReach
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA.LiteralDiagonal.Model.DynamicFund
open Aperture.PRA.LiteralDiagonal.StepDown
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def checkPR :PR 1:=
  let p:=first
  let t:=one first second
  let w:=one second second
  let a:=one topP p
  let b:=one bottomP p
  let m:=one baseP p
  eqIf (one stepAcceptPR p) (constant 1)
    (eqIf (leBit t (one widthCode w)) (constant 1)
      (eqIf (three baseOKPR t w m) (constant 1)
        (chooseZero (three iterPR t a w) (two foundPR t (pair a (pair w b))) (constant 1))
        (constant 1)) (constant 1)) (constant 1)
theorem checkExact (p t w:M):at1 checkPR (indexKey p t w)=O↔
    (stepAccept p→t≤ₚwidth w→BaseOK t w (baseM p)→iter t (topM p) w=Z→
      ∃i:M,i≤ₚt∧iter i (topM p) w=bottomM p) := by
  unfold checkPR at1 indexKey
  let v:=push (pairN p (pairN t w)) Fin.elim0
  let tp:=one first (second:PR 1)
  let wp:=one second (second:PR 1)
  have ep:eval first v=p:=fstPair _ _
  have et:eval tp v=t:=by unfold tp;rw [oneE];change F (G (pairN p (pairN t w)))=t;rw [sndPair,fstPair]
  have ew:eval wp v=w:=by unfold wp;rw [oneE];change G (G (pairN p (pairN t w)))=w;rw [sndPair,sndPair]
  have ea:eval (one topP first) v=topM p:=by rw [oneE,ep];rfl
  have eb:eval (one bottomP first) v=bottomM p:=by rw [oneE,ep];rfl
  have em:eval (one baseP first) v=baseM p:=by rw [oneE,ep];rfl
  have ac:eval (one stepAcceptPR first) v=O↔stepAccept p:=by rw [oneE,ep];rfl
  have le:eval (leBit tp (one widthCode wp)) v=O↔t≤ₚwidth w:=by
    rw [leBitExact,et];rw [oneE,ew];rfl
  have ba:eval (three baseOKPR tp wp (one baseP first)) v=O↔BaseOK t w (baseM p):=by rw [threeE,et,ew,em];exact baseOKExact _ _ _
  have te:eval (three iterPR tp (one topP first) wp) v=iter t (topM p) w:=by rw [threeE,et,ea,ew];rfl
  have fo:eval (two foundPR tp (pair (one topP first) (pair wp (one bottomP first)))) v=O↔∃i:M,i≤ₚt∧iter i (topM p) w=bottomM p:=by
    rw [twoE,et,pairE,pairE,ea,ew,eb];exact foundExact _ _ _ _
  change eval (eqIf _ _ _ _) v=O↔_
  rw [eqIfE',constE]
  by_cases hp:stepAccept p
  · rw [ite_eq_left (show eval (one stepAcceptPR first) v=lit 1 from ac.mpr hp),eqIfE',constE]
    by_cases h:t≤ₚwidth w
    · rw [ite_eq_left (show eval (leBit tp (one widthCode wp)) v=lit 1 from le.mpr h),eqIfE',constE]
      by_cases hb:BaseOK t w (baseM p)
      · rw [ite_eq_left (show eval (three baseOKPR tp wp (one baseP first)) v=lit 1 from ba.mpr hb),chooseE,te]
        by_cases hz:iter t (topM p) w=Z
        · rw [hz,condZ,fo];simp [hp,h,hb,hz]
        · rw [condNZ hz,constE];simp [hp,h,hb,hz];rfl
      · rw [ite_eq_right (show eval (three baseOKPR tp wp (one baseP first)) v≠lit 1 from fun e=>hb (ba.mp e))];simp [hp,h,hb];rfl
    · rw [ite_eq_right (show eval (leBit tp (one widthCode wp)) v≠lit 1 from fun e=>h (le.mp e))];simp [hp,h];rfl
  · rw [ite_eq_right (show eval (one stepAcceptPR first) v≠lit 1 from fun e=>hp (ac.mp e))];simp [hp];rfl
private theorem pairLe (a b c d:M)(h:a≤ₚc)(k:b≤ₚd):pairN a b≤ₚpairN c d:=by
  unfold pairN
  exact leTrans (leAddRight (triMono (leTrans (leAddRight h b) (leAddLeft c k))) b) (leAddLeft _ k)
private theorem smallerKey (a b t u w v:M)(h:b<ₚa)(tu:u≤ₚt)(wv:v≤ₚw):indexKey b u v<ₚindexKey a t w:=by
  unfold indexKey
  have ee:=pairLe u v t w tu wv
  rcases ltOrEq ee with lt|eq
  · exact pairStrictBoth _ _ _ _ h lt
  · rw [eq];exact pairStrictLeft _ _ _ h
private theorem baseLower (t w m n:M)(h:BaseOK t w m)(le:n≤ₚm):BaseOK t w n:=by
  intro i hi
  rcases h _ hi with z|e
  · exact .inl z
  · exact .inr (leTrans le e)
private theorem widthSuffix (i t w:M)(hi:i≤ₚt)(ht:t≤ₚwidth w):t⊖ₚi≤ₚwidth (drop i w):=by
  have h:=leTrans hi ht
  rw [dropWidth _ _ h]
  rcases leOrLt (t⊖ₚi) (width w⊖ₚi) with le|lt
  · exact le
  · have e:=leAddLeft i lt
    rw [addS,invSub _ _ h,invSub _ _ hi] at e
    exact False.elim (notLT _ (leTrans e ht))
/-- Every actual accepted variable-base Fund/Compose/Prefix/Omega
receipt is traversed by any supplied terminal finite trajectory
whose active instruction bases are at least the receipt base.
The witness is the literal bounded PR least-hit selector.
This includes the exact increasing-base Hardy trace after coding it
as active instructions; no transfinite induction is used. -/
theorem receiptReach (p t w:M)(hp:stepAccept p)(ht:t≤ₚwidth w)
    (base:BaseOK t w (baseM p))(term:iter t (topM p) w=Z):
    let i:=DynamicFund.hitWithin t (topM p) w (bottomM p)
    i≤ₚt∧iter i (topM p) w=bottomM p := by
  have all:∀ q:M,at1 checkPR q=O:=by
    apply strongBool1
    intro q ih
    let p:=F q;let t:=F (G q);let w:=G (G q)
    have eq:indexKey p t w=q:=by unfold indexKey p t w;rw [decodePair,decodePair]
    rw [←eq]
    apply (checkExact _ _ _).mpr
    intro hp ht base term
    obtain ⟨_,_,rule⟩:=(stepLocal p).mp hp
    rcases rule with fund|cmp|pre|om
    · have h:=fundReach (topM p) t w (baseM p) ht base term
      dsimp only at h
      exact ⟨_,h.1,h.2.trans fund.2.symm⟩
    · obtain ⟨_,⟨hl,al⟩,⟨hr,ar⟩,top,bot,mid,em⟩:=cmp
      have bases:baseM (leftM p)≤ₚbaseM p∧baseM (rightM p)≤ₚbaseM p:=by rw [em];exact (normMaxLe _ _ _).mp (leR _)
      have termL:iter t (topM (leftM p)) w=Z:=top ▸ term
      obtain ⟨i,hi,eI⟩:=(checkExact _ _ _).mp (ih _ (eq ▸ smallerKey p (leftM p) t t w w hl (leR _) (leR _))) al ht (baseLower _ _ _ _ base bases.1) termL
      let u:=t⊖ₚi
      let W:=drop i w
      have sum:i⊕ₚu=t:=invSub _ _ hi
      have termR:iter u (topM (rightM p)) W=Z:=by rw [←mid,←eI,←top,←iterDrop,sum];exact term
      have uLe:u≤ₚt:=by rw [←sum];exact leParts' _ _
      obtain ⟨j,hj,eJ⟩:=(checkExact _ _ _).mp (ih _ (eq ▸ smallerKey p (rightM p) t u w W hr uLe (dropCodeLe _ _))) ar (widthSuffix _ _ _ hi ht) (baseLower _ _ _ _ (baseDrop _ _ _ _ base hi) bases.2) termR
      refine ⟨i⊕ₚj,by rw [←sum];exact leAddLeft _ hj,?_⟩
      rw [iterDrop,top,eI,mid,eJ,bot]
    · obtain ⟨_,⟨hl,al⟩,top,bot,em⟩:=pre
      have tm:iter t (appendM (argM p) (topM (leftM p))) w=Z:=top ▸ term
      have termL:=terminalAppendSuffix _ _ _ _ tm
      obtain ⟨i,hi,eI⟩:=(checkExact _ _ _).mp (ih _ (eq ▸ smallerKey p (leftM p) t t w w hl (leR _) (leR _))) al ht (em ▸ base) termL
      obtain ⟨j,hj,eJ⟩:=prefixReceipt i (topM (leftM p)) (bottomM (leftM p)) (argM p) w eI
      exact ⟨j,leTrans hj hi,by rw [top,bot,eJ]⟩
    · obtain ⟨_,⟨hl,al⟩,top,bot,em⟩:=om
      let W:=projection t (topM (leftM p)) w
      have tm:iter t (consN (topM (leftM p)) Z) w=Z:=top ▸ term
      have proj:iter t (topM (leftM p)) W=Z:=terminalProjection _ _ _ tm
      have wt:t≤ₚwidth W:=by rw [show width W=t from projectionWidth _ _ _];exact leR _
      have wb:W≤ₚw:=projectionBound _ _ _ ht
      obtain ⟨i,hi,eI⟩:=(checkExact _ _ _).mp (ih _ (eq ▸ smallerKey p (leftM p) t t w W hl (leR _) wb)) al wt (baseProjection _ _ _ _ (em ▸ base)) proj
      obtain ⟨j,hj,eJ⟩:=singletonLift t i (topM (leftM p)) (bottomM (leftM p)) w hi tm eI
      exact ⟨j,hj,by rw [top,bot,eJ]⟩
  obtain ⟨i,hi,h⟩:=(checkExact p t w).mp (all _) hp ht base term
  have exactHit:=DynamicFund.hitWithinExact _ _ _ _ _ hi h
  exact ⟨exactHit.1,exactHit.2.1⟩
#print axioms receiptReach
end Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
