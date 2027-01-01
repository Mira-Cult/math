import OrdinalAnalysisAdaptersPAClockReflection436.OmegaTraceProjection
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem fundIterZeroStable (t n:M):fundIter t Z n=Z := by
  apply Model.induction (fun t=>fundIter t Z n=Z) (by unfold fundIter;pra_matrix)
  · rw [fundIterZero]
  · intro i ih;rw [fundIterSucc,ih,fundZero]
theorem fundIterAfterZero (s t a n:M)(h:s≤ₚt)(zero:fundIter s a n=Z):fundIter t a n=Z := by
  have e:=invSub s t h
  rw [←e,fundIterAdd,zero,fundIterZeroStable]
theorem lastFundOne (w n:M)(live:w≠Z)(h:fundM w n=Z):w=consN Z Z := by
  rcases splitWord w with z|⟨a,r,e⟩
  · contradiction
  · rw [e,fundCons] at h
    by_cases rz:r=Z
    · rw [ite_eq_left rz] at h
      by_cases az:a=Z
      · rw [e,az,rz]
      · rw [ite_eq_right az] at h
        by_cases s:succM a n=Z
        · rw [ite_eq_left s] at h;exact False.elim (Equations.nz _ h)
        · rw [ite_eq_right s,copiesSucc] at h;exact False.elim (Equations.nz _ h)
    · rw [ite_eq_right rz] at h;exact False.elim (Equations.nz _ h)

def crossTest :PR 2:=
  let a:=one first (.proj 1)
  let n:=one first (one second (.proj 1))
  let k:=one second (one second (.proj 1))
  ltIf k (three headCountPR (.proj 0) a n) (constant 1) .zero
theorem crossExact (i a n k:M):at2 crossTest i (pairN a (pairN n k))=O↔k<ₚheadCount i a n := by
  unfold crossTest at2
  let v:=push i (push (pairN a (pairN n k)) Fin.elim0)
  have e:eval (one second (one second (.proj 1))) v=k:=by simp only [oneE,gE,Equations.proj];change G (G (pairN a (pairN n k)))=k;rw [sndPair,sndPair]
  have f:eval (three headCountPR (.proj 0) (one first (.proj 1)) (one first (one second (.proj 1)))) v=headCount i a n := by
    simp only [threeE,Equations.proj,oneE,fE,gE]
    change headCount i (F (pairN a (pairN n k))) (F (G (pairN a (pairN n k))))=_
    rw [fstPair,sndPair,fstPair]
  change eval (ltIf _ _ _ _) v=O↔_
  by_cases h:k<ₚheadCount i a n
  · have hx:eval (one second (one second (.proj 1))) v<ₚeval (three headCountPR (.proj 0) (one first (.proj 1)) (one first (one second (.proj 1)))) v:=by rw [e,f];exact h
    rw [ltIfYes _ _ _ _ _ hx,constE];simp [h];rfl
  · have hx:eval (three headCountPR (.proj 0) (one first (.proj 1)) (one first (one second (.proj 1)))) v≤ₚeval (one second (one second (.proj 1))) v:=by rw [e,f];exact (leOrLt _ _).resolve_right h
    rw [ltIfNo _ _ _ _ _ hx,Equations.zero];simp [h,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
def firstCross (t a n k:M):M:=at2 (selectWithin crossTest) t (pairN a (pairN n k))
theorem firstCrossExact (t a n k:M)(h:k<ₚheadCount t a n):
    firstCross t a n k≤ₚt∧k<ₚheadCount (firstCross t a n k) a n∧
    (∀ i:M,i<ₚfirstCross t a n k→¬k<ₚheadCount i a n) := by
  have ok:at2 crossTest t (pairN a (pairN n k))=O:=(crossExact _ _ _ _).mpr h
  have sel:=selectWithinModel crossTest t (pairN a (pairN n k)) ok
  change at2 (leastAccept crossTest) (firstCross t a n k) (pairN a (pairN n k))=O at sel
  obtain ⟨good,early⟩:=(leastAcceptModelLocal _ _ _).mp sel
  refine ⟨?_,(crossExact _ _ _ _).mp good,?_⟩
  · rcases leOrLt (firstCross t a n k) t with e|e
    · exact e
    · exact False.elim (earlierRejects _ _ _ _ ok e early)
  · intro i hi hi'
    exact earlierRejects _ _ _ _ ((crossExact _ _ _ _).mpr hi') hi early

theorem crossPrior (i a n k:M)(before:¬k<ₚheadCount i a n)(after:k<ₚheadCount (S i) a n):
    headCount i a n=k∧tail (fundIter i (consN a Z) n)=Z := by
  rw [headCountSucc] at after
  by_cases z:tail (fundIter i (consN a Z) n)=Z
  · rw [ite_eq_left z] at after
    have le:(headCount i a n)≤ₚk:=(leOrLt _ _).resolve_right before
    rcases ltOrEq le with lt|eq
    · exact False.elim (notLT _ (leTrans lt (lePred after)))
    · exact ⟨eq,z⟩
  · rw [ite_eq_right z] at after;exact False.elim (before after)

/-- If a supplied terminal orbit of omega^a exists and the exponent
orbit visits b (at any supplied index), the parent orbit actually
visits the singleton omega^b before its first zero. This is a bounded
fundamental-sequence witness, not an unbounded termination claim. -/
theorem omegaLiftBounded (t j a b n:M)(term:fundIter t (consN a Z) n=Z)(exp:fundIter j a n=b):
    ∃ i:M,i<ₚfirstFundZero t (consN a Z) n∧fundIter i (consN a Z) n=consN b Z := by
  let T:=firstFundZero t (consN a Z) n
  have e:=firstFundZeroExact t (consN a Z) n term
  dsimp only at e
  change T≤ₚt∧fundIter T (consN a Z) n=Z∧(∀ i:M,i<ₚT→fundIter i (consN a Z) n≠Z) at e
  rcases casesZS T with hz|⟨u,hu⟩
  · have z:=e.2.1;rw [hz,fundIterZero] at z;exact False.elim (Equations.nz _ z)
  · have ul:u<ₚT:=hu ▸ leR _
    have live:=e.2.2 u ul
    have termU:fundM (fundIter u (consN a Z) n) n=Z:=by rw [←fundIterSucc,←hu];exact e.2.1
    have last:=lastFundOne _ _ live termU
    have headZeroExp:fundIter (headCount u a n) a n=Z:=by
      rw [←headCountExact u a n,last,headCons]
    let k:=if j≤ₚheadCount u a n then j else headCount u a n
    have kle:k≤ₚheadCount u a n:=by
      dsimp [k]
      split
      · assumption
      · exact leR _
    have kb:fundIter k a n=b:=by
      dsimp [k]
      by_cases h:j≤ₚheadCount u a n
      · rw [ite_eq_left h];exact exp
      · rw [ite_eq_right h,headZeroExp]
        have ex0:=fundIterAfterZero (headCount u a n) j a n (by
          rcases leOrLt j (headCount u a n) with q|q
          · contradiction
          · exact leTrans (leStep _) q) headZeroExp
        exact ex0.symm.trans exp
    have cross:k<ₚheadCount T a n:=by
      rw [hu,headCountSucc,last,tailCons,ite_eq_left (show (Z:M)=Z from rfl)]
      exact leSucc kle
    have c:=firstCrossExact T a n k cross
    let v:=firstCross T a n k
    change v≤ₚT∧k<ₚheadCount v a n∧(∀ i:M,i<ₚv→¬k<ₚheadCount i a n) at c
    rcases casesZS v with vz|⟨i,vi⟩
    · have hh:=c.2.1;rw [vz,headCountZero] at hh;exact False.elim (noSuccZ _ hh)
    · have iv:i<ₚv:=vi ▸ leR _
      have it:i<ₚT:=leTrans iv c.1
      have pr:=crossPrior i a n k (c.2.2 i iv) (vi ▸ c.2.1)
      refine ⟨i,it,?_⟩
      have hhead:=headCountExact i a n;rw [pr.1,kb] at hhead
      rw [consParts _ (e.2.2 i it)]
      change consN (head (fundIter i (consN a Z) n)) (tail (fundIter i (consN a Z) n))=consN b Z
      rw [hhead,pr.2]

#print axioms omegaLiftBounded
end Aperture.PRA.LiteralDiagonal.Model
