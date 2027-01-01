import OrdinalAnalysisAdaptersPAClockReflection436.DynamicFundTrace
import OrdinalAnalysisAdaptersPAClockReflection436.OmegaTraceProjection
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Aperture.PRA.LiteralDiagonal.Model.DynamicFund
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem dropAppendLive (i p u:M)(live:drop i p≠Z):drop i (appendM p u)=appendM (drop i p) u := by
  apply Model.induction (fun i=>drop i p≠Z→drop i (appendM p u)=appendM (drop i p) u)
    (by unfold drop appendM;pra_matrix) ?_ ?_ i live
  · intro _;rw [dropZ,dropZ]
  · intro j ih live
    have old:drop j p≠Z:=by intro z;apply live;rw [dropS,z,tail,predZ,sndZ]
    have e:drop j p=consN (head (drop j p)) (tail (drop j p)):=(consDecode old).symm
    rw [dropS,ih old,dropS]
    nth_rewrite 1 [e]
    rw [appendCons,tailCons]
theorem slotAppendLive (i p u:M)(h:i<ₚwidth p):slot i (appendM p u)=slot i p := by
  have nz:drop i p≠Z:=(bounds).mp h
  unfold slot;rw [dropAppendLive _ _ _ nz,appendHead _ _ nz]
theorem dropAppendEnd (p u:M):drop (width p) (appendM p u)=u := by
  rcases casesZS (width p) with z|⟨i,z⟩
  · have e:p=Z:=by have h:=widthEnd p;rw [z,dropZ] at h;exact h
    rw [z,e,appendZero,dropZ]
  · have nz:drop i p≠Z:=bounds.mp (show i<ₚwidth p from by rw [z];exact leR _)
    have e:drop i p=consN (head (drop i p)) (tail (drop i p)):=(consDecode nz).symm
    have tailz:tail (drop i p)=Z:=by have h:=widthEnd p;rw [z,dropS] at h;exact h
    rw [z,dropS,dropAppendLive _ _ _ nz,e,appendCons,tailCons]
    -- tailz is the original trailing word.
    rw [tailz,appendZero]
theorem widthAppend (p u:M):width (appendM p u)=width p⊕ₚwidth u := by
  have e:drop (width p⊕ₚwidth u) (appendM p u)=Z:=by rw [dropPlus,dropAppendEnd,widthEnd]
  have upper:width (appendM p u)≤ₚwidth p⊕ₚwidth u:=(leOrLt _ _).resolve_right (fun h=>bounds.mp h e)
  have lower:width p⊕ₚwidth u≤ₚwidth (appendM p u):=by
    apply (leOrLt _ _).resolve_right
    intro lt
    let j:=width (appendM p u)
    rcases leOrLt (width p) j with pLe|pGt
    · have sum:width p⊕ₚ(j⊖ₚwidth p)=j:=invSub _ _ pLe
      have jj:j⊖ₚwidth p<ₚwidth u:=by
        have ee:width p⊕ₚ(j⊖ₚwidth p)<ₚwidth p⊕ₚwidth u:=sum.symm ▸ lt
        rcases leOrLt (width u) (j⊖ₚwidth p) with le|lt
        · have hh:=leAddLeft (width p) le
          exact False.elim (notLT _ (leTrans ee hh))
        · exact lt
      have zero:drop (j⊖ₚwidth p) u=Z:=by
        rw [←dropAppendEnd p u,←dropPlus,sum,widthEnd]
      exact bounds.mp jj zero
    · have nz:drop j p≠Z:=bounds.mp pGt
      have h:=dropAppendLive j p u nz
      rw [widthEnd] at h
      exact appendNonempty _ _ nz h.symm
  rcases ltOrEq upper with lt|eq
  · exact False.elim (notLT _ (leTrans lt lower))
  · exact eq

def snoc (p v:M):M:=appendM p (consN v Z)
theorem widthSnoc (p v:M):width (snoc p v)=S (width p):=by unfold snoc;rw [widthAppend,widthCons,widthNil,addS,addZ]
theorem slotSnocBefore (i p v:M)(h:i<ₚwidth p):slot i (snoc p v)=slot i p:=slotAppendLive _ _ _ h
theorem slotSnocLast (p v:M):slot (width p) (snoc p v)=v:=by unfold slot snoc;rw [dropAppendEnd,headCons]
theorem iterAgree (t a p q:M)(h:∀ i:M,i<ₚt→slot i p=slot i q):iter t a p=iter t a q := by
  -- QF bounded scan permits internal induction on the shared prefix.
  let check:PR 2:=eqIf (two slotPR (.proj 0) (one first (.proj 1))) (two slotPR (.proj 0) (one second (.proj 1))) (constant 1) .zero
  have iff (n:M):at2 (every check) n (pairN p q)=O ↔ ∀ i:M,i<ₚn→slot i p=slot i q := by
    rw [everyIff]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro _
    unfold check at2
    simp only [eqIfE',twoE,oneE,Equations.proj,fE,gE,constE,Equations.zero]
    change (if at2 slotPR i (F (pairN p q))=at2 slotPR i (G (pairN p q)) then (O:M) else Z)=O↔_
    rw [fstPair,sndPair,slotExact,slotExact]
    split <;> simp_all [show (Z:M)≠(O:M) from fun e=>Equations.nz _ e.symm]
  apply Model.induction (fun t=>at2 (every check) t (pairN p q)=O→iter t a p=iter t a q)
    (by unfold iter;pra_matrix) ?_ ?_ t ((iff t).mpr h)
  · intro _;rw [iterZero,iterZero]
  · intro i ih he
    have e:∀ j:M,j<ₚS i→slot j p=slot j q:=(iff _).mp he
    have old:=ih ((iff _).mpr (fun j hj=>e j (leTrans hj (leStep _))))
    rw [iterSucc,iterSucc,old,e i (leR _)]
theorem iterSnoc (p v a:M):iter (S (width p)) a (snoc p v)=act (iter (width p) a p) v := by
  rw [iterSucc,slotSnocLast,iterAgree _ _ _ _ (fun i h=>slotSnocBefore _ _ _ h)]
#print axioms widthAppend
#print axioms iterSnoc
end Aperture.PRA.LiteralDiagonal.Model.DynamicFund
