import OrdinalAnalysisAdaptersPAClockReflection436.FixedFundTrace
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

/-- Explicit numeric base schedule, encoded as a packed word.
No hidden higher-type choice or totality of ordinal descent. -/
def dropPR :PR 2:=.recN (.proj 0) (tl (.proj 0))
def slotPR :PR 2:=one (hd (.proj 0)) dropPR
theorem dropExact (i w:M):at2 dropPR i w=drop i w := by
  apply Model.induction (fun i=>at2 dropPR i w=drop i w) (by unfold drop;pra_matrix)
  · rw [dropZ];unfold at2 dropPR;rw [Equations.recZ,Equations.proj];rfl
  · intro j ih
    rw [dropS,show at2 dropPR (S j) w=tail (at2 dropPR j w) from by unfold at2 dropPR;rw [Equations.recS,tailE,Equations.proj];rfl,ih]
theorem slotExact (i w:M):at2 slotPR i w=slot i w := by
  unfold slotPR at2
  rw [oneE]
  unfold at1
  rw [headE,Equations.proj]
  change head (at2 dropPR i w)=_
  rw [dropExact];rfl
def actPR :PR 2:=chooseZero (.proj 1) (.proj 0)
  (one second (two dataPR (.proj 0) (one Code.pred (.proj 1))))
def act (a n:M):M:=at2 actPR a n
theorem actExact (a n:M):act a n=if n=Z then a else fundM a (P n):=by
  unfold act actPR at2
  simp only [chooseE,oneE,twoE,Equations.proj,gE,predE]
  change cond n a (fundM a (P n))=_
  by_cases h:n=Z
  · rw [h,condZ,ite_eq_left rfl]
  · rw [condNZ h,ite_eq_right h]
theorem actZero (n:M):act Z n=Z:=by rw [actExact];split <;> first | rfl | exact fundZero _
theorem actAppend (p a n:M)(ha:a≠Z):act (appendM p a) n=appendM p (act a n):=by
  rw [actExact,actExact]
  split
  · rfl
  · exact fundAppend _ _ _ ha
def iterPR :PR 3:=.recN (.proj 0)
  (two actPR (.proj 0) (two slotPR (.proj 1) (.proj 3)))
def iter (t a w:M):M:=at3 iterPR t a w
theorem iterZero (a w:M):iter Z a w=a:=by unfold iter at3 iterPR;rw [Equations.recZ,Equations.proj];rfl
theorem iterSucc (t a w:M):iter (S t) a w=act (iter t a w) (slot t w) := by
  unfold iter at3 iterPR
  rw [Equations.recS,twoE,Equations.proj,twoE,Equations.proj,Equations.proj]
  change act (iter t a w) (at2 slotPR t w)=_
  rw [slotExact];rfl
theorem iterDrop (t u a w:M):iter (t⊕ₚu) a w=iter u (iter t a w) (drop t w):=by
  apply Model.induction (fun u=>iter (t⊕ₚu) a w=iter u (iter t a w) (drop t w)) (by unfold iter drop;pra_matrix)
  · rw [addZ,iterZero]
  · intro j ih
    rw [addS,iterSucc,ih,iterSucc]
    unfold slot
    rw [dropPlus]
theorem iterLivePrior (t a w:M)(h:iter (S t) a w≠Z):iter t a w≠Z:=by
  intro z;apply h;rw [iterSucc,z,actZero]
theorem prefixLive (t a p w:M)(h:iter t a w≠Z):iter t (appendM p a) w=appendM p (iter t a w):=by
  apply Model.induction (fun t=>iter t a w≠Z→iter t (appendM p a) w=appendM p (iter t a w)) (by unfold iter appendM;pra_matrix) ?_ ?_ t h
  · intro _;rw [iterZero,iterZero]
  · intro j ih live
    have old:=iterLivePrior j a w live
    rw [iterSucc,ih old,actAppend _ _ _ old,iterSucc]

def hitTest :PR 2:=eqIf (three iterPR (.proj 0) (one first (.proj 1)) (one first (one second (.proj 1)))) (one second (one second (.proj 1))) (constant 1) .zero
def key (a w b:M):M:=pairN a (pairN w b)
def hitWithin (t a w b:M):M:=at2 (selectWithin hitTest) t (key a w b)
theorem hitExact (i a w b:M):at2 hitTest i (key a w b)=O↔iter i a w=b:=by
  unfold hitTest at2 key
  simp only [eqIfE',threeE,oneE,Equations.proj,fE,gE,fstPair,sndPair,constE,Equations.zero]
  change (if iter i (F (pairN a (pairN w b))) (F (G (pairN a (pairN w b))))=G (G (pairN a (pairN w b))) then (O:M) else Z)=O↔_
  rw [fstPair,sndPair,fstPair,sndPair]
  split <;> simp_all [show (Z:M)≠(O:M) from fun e=>Equations.nz _ e.symm]
theorem hitWithinExact (t a w b i:M)(hi:i≤ₚt)(eq:iter i a w=b):
    hitWithin t a w b≤ₚt∧iter (hitWithin t a w b) a w=b∧(∀ j:M,j<ₚhitWithin t a w b→iter j a w≠b) := by
  have ok:at2 hitTest i (key a w b)=O:=(hitExact _ _ _ _).mpr eq
  have nz:selectedM hitTest (S t) (key a w b)≠Z:=by
    intro z
    have no:earlierM hitTest (S t) (key a w b)=Z:=(selectedInvariant hitTest (key a w b) (S t)).1 z
    exact earlierRejects _ _ _ _ ok (leSucc hi) no
  have law:hitWithin t a w b=P (selectedM hitTest (S t) (key a w b)):=by
    unfold hitWithin selectWithin at2 selectedM
    rw [oneE,twoE,incE,Equations.proj,Equations.proj]
    rfl
  have sel:at2 (leastAccept hitTest) (hitWithin t a w b) (key a w b)=O:=by
    rw [law];exact (selectedInvariant _ _ _).2.2 nz
  obtain ⟨good,early⟩:=(leastAcceptModelLocal _ _ _).mp sel
  refine ⟨?_,(hitExact _ _ _ _).mp good,?_⟩
  · rcases leOrLt (hitWithin t a w b) t with e|e
    · exact e
    · exact False.elim (earlierRejects _ _ _ _ ok (leTrans (leSucc hi) e) early)
  · intro j hj z
    exact earlierRejects _ _ _ _ ((hitExact _ _ _ _).mpr z) hj early

theorem prefixReceipt (t a b p w:M)(h:iter t a w=b):
    ∃ j:M,j≤ₚt∧iter j (appendM p a) w=appendM p b := by
  by_cases bz:b=Z
  · rw [bz] at h ⊢
    have e:=hitWithinExact t a w Z t (leR _) h
    refine ⟨hitWithin t a w Z,e.1,?_⟩
    rcases casesZS (hitWithin t a w Z) with z|⟨i,z⟩
    · have az:a=Z:=by rw [z,iterZero] at e;exact e.2.1
      rw [z,iterZero,az]
    · have live:=e.2.2 i (z ▸ leR _)
      have hz:iter (S i) a w=Z:=z ▸ e.2.1
      rw [z,iterSucc,prefixLive _ _ _ _ live,actAppend _ _ _ live,←iterSucc,hz]
  · exact ⟨t,leR _,by rw [prefixLive _ _ _ _ (h ▸ bz),h]⟩

#print axioms iterDrop
#print axioms prefixReceipt
end Aperture.PRA.LiteralDiagonal.Model.DynamicFund
