import OrdinalAnalysisAdaptersPAClockReflection436.DynamicOmegaProjection
import OrdinalAnalysisAdaptersPAClockReflection436.FundParameter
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

def baseTest :PR 2:=
  let v:=two slotPR (.proj 0) (one first (.proj 1))
  chooseZero v (constant 1) (leBit (one second (.proj 1)) (one Code.pred v))
def baseOKPR :PR 3:=two (every baseTest) (.proj 0) (pair (.proj 1) (.proj 2))
def BaseOK (t w m:M):Prop:=∀ i:M,i<ₚt→slot i w=Z∨m≤ₚP (slot i w)
theorem baseTestExact (i w m:M):at2 baseTest i (pairN w m)=O↔slot i w=Z∨m≤ₚP (slot i w) := by
  unfold baseTest at2
  rw [chooseE,twoE,oneE,Equations.proj,Equations.proj]
  change cond (at2 slotPR i (F (pairN w m))) _ _=O↔_
  rw [fstPair,slotExact]
  by_cases z:slot i w=Z
  · rw [z,condZ,constE];simp;rfl
  · rw [condNZ z,leBitExact,oneE,oneE,Equations.proj,predE,twoE,oneE,Equations.proj,Equations.proj]
    change G (pairN w m)≤ₚP (at2 slotPR i (F (pairN w m)))↔_
    rw [fstPair,sndPair,slotExact];simp [z]
theorem baseOKExact (t w m:M):at3 baseOKPR t w m=O↔BaseOK t w m:=by
  unfold baseOKPR at3
  simp only [twoE,Equations.proj,pairE]
  change at2 (every baseTest) t (pairN w m)=O↔_
  rw [everyIff]
  unfold BaseOK
  simp only [baseTestExact]
theorem baseProjection (t a w m:M)(h:BaseOK t w m):BaseOK t (projection t a w) m:=by
  intro i hi
  rw [projectionSlot _ _ _ _ hi,projStepExact]
  split
  · exact h _ hi
  · exact .inl rfl
theorem baseDrop (i t w m:M)(h:BaseOK t w m)(hi:i≤ₚt):BaseOK (t⊖ₚi) (drop i w) m := by
  intro j hj
  have sum:i⊕ₚ(t⊖ₚi)=t:=invSub _ _ hi
  have b:i⊕ₚj<ₚt:=by
    rw [←sum]
    have e:=leAddLeft i hj
    rw [addS] at e;exact e
  have eq:slot j (drop i w)=slot (i⊕ₚj) w:=by unfold slot;rw [dropPlus]
  rw [eq];exact h _ b
theorem dropCodeLe (i w:M):drop i w≤ₚw:=by
  apply Model.induction (fun i=>drop i w≤ₚw) (by unfold drop LEq;pra_matrix)
  · rw [dropZ];exact leR _
  · intro j ih
    rw [dropS]
    by_cases z:drop j w=Z
    · rw [z,tail,predZ,sndZ];exact leZ _
    · exact leTrans (leTrans (leStep _) (show tail (drop j w)<ₚdrop j w from shortTail z)) ih
theorem dropWidth (i w:M)(hi:i≤ₚwidth w):width (drop i w)=width w⊖ₚi:=by
  apply Model.induction (fun i=>i≤ₚwidth w→width (drop i w)=width w⊖ₚi) (by unfold drop width LEq;pra_matrix) ?_ ?_ i hi
  · intro _;rw [dropZ,subZ]
  · intro j ih h
    have lt:j<ₚwidth w:=h
    have old:=ih (leTrans (leStep _) lt)
    have nz:drop j w≠Z:=bounds.mp lt
    have widthEq:width (drop j w)=S (width (tail (drop j w))):=by nth_rewrite 1 [←consDecode nz];rw [widthCons]
    rw [dropS,subS,←old,widthEq,predS]
def changedTest :PR 2:=eqIf (three iterPR (.proj 0) (one first (.proj 1)) (one second (.proj 1))) (one first (.proj 1)) .zero (constant 1)
def firstChange (t a w:M):M:=at2 (selectWithin changedTest) t (pairN a w)
theorem changedExact (i a w:M):at2 changedTest i (pairN a w)=O↔iter i a w≠a:=by
  unfold changedTest at2
  simp only [eqIfE',threeE,oneE,Equations.proj,fE,gE,constE,Equations.zero]
  change (if iter i (F (pairN a w)) (G (pairN a w))=F (pairN a w) then Z else (O:M))=O↔_
  rw [fstPair,sndPair]
  split <;> simp_all [show (Z:M)≠(O:M) from fun h=>Equations.nz _ h.symm]
theorem firstChangeExact (t a w:M)(term:iter t a w≠a):
    firstChange t a w≤ₚt∧iter (firstChange t a w) a w≠a∧
      ∀i:M,i<ₚfirstChange t a w→iter i a w=a := by
  have ok:at2 changedTest t (pairN a w)=O:=(changedExact _ _ _).mpr term
  have sel:=selectWithinModel changedTest t (pairN a w) ok
  change at2 (leastAccept changedTest) (firstChange t a w) (pairN a w)=O at sel
  obtain ⟨good,early⟩:=(leastAcceptModelLocal _ _ _).mp sel
  refine ⟨?_,(changedExact _ _ _).mp good,?_⟩
  · rcases leOrLt (firstChange t a w) t with e|e
    · exact e
    · exact False.elim (earlierRejects _ _ _ _ ok e early)
  · intro i hi
    by_contra ne
    exact earlierRejects _ _ _ _ ((changedExact _ _ _).mpr ne) hi early
theorem firstActive (t a w m:M)(h:BaseOK t w m)(az:a≠Z)(term:iter t a w=Z):
    ∃ i:M,S i≤ₚt∧slot i w≠Z∧m≤ₚP (slot i w)∧iter (S i) a w=fundM a (P (slot i w)) := by
  have ne:iter t a w≠a:=term.symm ▸ (show (Z:M)≠a from Ne.symm az)
  have e:=firstChangeExact _ _ _ ne
  rcases casesZS (firstChange t a w) with z|⟨i,z⟩
  · have c:=e.2.1;rw [z,iterZero] at c;exact False.elim (c rfl)
  · have low:S i≤ₚt:=z ▸ e.1
    have prev:=e.2.2 i (z ▸ leR _)
    have now:iter (S i) a w≠a:=z ▸ e.2.1
    have nz:slot i w≠Z:=by intro q;apply now;rw [iterSucc,prev,actExact,q,ite_eq_left rfl]
    refine ⟨i,low,nz,(h _ low).resolve_left nz,?_⟩
    rw [iterSucc,prev,actExact,ite_eq_right nz]
#print axioms baseOKExact
#print axioms dropWidth
#print axioms firstActive
end Aperture.PRA.LiteralDiagonal.Model.DynamicFund
