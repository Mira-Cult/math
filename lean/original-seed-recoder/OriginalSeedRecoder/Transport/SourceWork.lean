import OriginalSeedRecoder.Transport.SourceDemand

/-! Context- and age-sensitive induction step for ticket decoration.
    Every occurrence uses the full private program stored in the row. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select)
variable {M : Type} [Ops M] [Model M]

theorem extra {x n : M} (h : S x ≤ₚ n) : ∃ u, n = S u :=
  ⟨P n,(pos (show n ≠ Z from fun e => noSuccZ _ (e ▸ h))).symm⟩

set_option maxHeartbeats 1000000 in
theorem step (B : Backend) (v d D g p t n k a b i q r l z : M)
    (L : ready B l (pairN (nextAge k n) (leftField (pairN v d) D g p k a b q)))
    (R : ready B z (pairN (P n) (rightField (pairN v d) D g a i r))) :
    Sound B v d D g p t (tree (mark k a b i q r) l z) n := by
  intro h depth wid
  rw [caseIff] at h
  rw [Live,dress,dressed]
  rcases h with ⟨rfl,rfl,u⟩|⟨rfl,h,rfl,rfl,e,x,y,f,w⟩|⟨rfl,h,rfl,rfl,e,m,x,f⟩|
    ⟨rfl,h,j,rfl,rfl,e⟩|⟨rfl,h,rfl,e,w⟩|⟨rfl,h,rfl,e,w⟩|⟨rfl,h,e⟩
  · refine ⟨row0.mpr ⟨pick d n g i u.1,u⟩,?_⟩
    rw [ticketVar];exact BodyOK.pick ..
  · rw [bindN,fstPair] at depth
    rw [pw,bindN,sndPair,fstPair] at wid
    obtain ⟨n,rfl⟩ := extra depth
    simp (config := {decide := true}) only [leftField,nextAge,eqvLit,ite_true,ite_false,predS] at L h ⊢
    change ready B l (request v d (consN O D) (consN a (weak g)) q b n) at L
    rw [atRequest] at L
    obtain ⟨c,jl⟩ := L h (lePred depth) wid
    refine ⟨row1.mpr ⟨c,bind ..,rfl,e,x,y,f,w⟩,?_⟩
    rw [ticketBind,predS];exact (BodyOK.bind (ticketHeight ..)).mpr jl
  · rw [bindN,fstPair] at depth
    rw [pw,bindN,sndPair,fstPair] at wid
    obtain ⟨n,rfl⟩ := extra depth
    simp (config := {decide := true}) only [leftField,nextAge,eqvLit,ite_true,ite_false,predS] at L h ⊢
    change ready B l (request v d (consN Z D) (lift (weak g)) q a n) at L
    rw [atRequest] at L
    obtain ⟨c,jl⟩ := L h (lePred depth) wid
    refine ⟨row2.mpr ⟨c,bind ..,rfl,e,m,x,f⟩,?_⟩
    rw [ticketBind,predS];exact (BodyOK.bind (ticketHeight ..)).mpr jl
  · rw [feedN,fstPair] at depth
    rw [pw,feedN,sndPair,fstPair] at wid
    obtain ⟨n,rfl⟩ := extra depth
    simp (config := {decide := true}) only [leftField,nextAge,eqvLit,ite_true,ite_false,predS] at L h ⊢
    change ready B l (request v d D g q (arrow a b) n) at L
    rw [atRequest] at L
    obtain ⟨c,jl⟩ := L h (leTrans (maxLeft _ _) (lePred depth)) (leTrans (maxLeft _ _) wid)
    rw [predS] at R
    change ready B z (request v d D g r (opened a i) n) at R
    rw [atRequest] at R
    obtain ⟨u,jr⟩ := R j (leTrans (maxRight _ _) (lePred depth)) (leTrans (maxRight _ _) wid)
    rw [restOf,Exec.eqvMiss _ _ (ltNe (Exec.ltLit (show 3 < 4 by decide))),predS]
    refine ⟨row3.mpr ⟨c,u,feed ..,rfl,e⟩,?_⟩
    rw [ticketFeed,predS];exact (BodyOK.feed (ticketHeight ..) (ticketHeight ..)).mpr ⟨jl,jr⟩
  · rw [sealN,fstPair] at depth
    rw [pw,sealN,sndPair,fstPair] at wid
    obtain ⟨n,rfl⟩ := extra depth
    simp (config := {decide := true}) only [leftField,nextAge,eqvLit,ite_false,predS] at L h ⊢
    change ready B l (request v d D g q (uni a) n) at L
    rw [atRequest] at L
    obtain ⟨c,jl⟩ := L h (lePred depth) (leTrans (maxLeft _ _) wid)
    obtain ⟨k0,w0⟩ := w (leTrans (maxRight _ _) wid)
    rw [restOf,Exec.eqvHit _ _ rfl]
    refine ⟨row4.mpr ⟨c,«seal» ..,e,k0⟩,?_⟩
    rw [ticketSeal,predS];exact (BodyOK.seal (ticketHeight ..)).mpr ⟨jl,w0⟩
  · rw [replayN,fstPair] at depth
    rw [pw,replayN,sndPair,fstPair] at wid
    obtain ⟨n,rfl⟩ := extra depth
    simp (config := {decide := true}) only [leftField,nextAge,eqvLit,ite_false,predS] at L h ⊢
    change ready B l (request v d D g q (uni a) n) at L
    rw [atRequest] at L
    obtain ⟨c,jl⟩ := L h (lePred depth) wid
    refine ⟨row5.mpr ⟨c,replay ..,e,w⟩,?_⟩
    rw [ticketReplay,predS];exact (BodyOK.replay (ticketHeight ..)).mpr jl
  · simp (config := {decide := true}) only [leftField,nextAge,eqvLit,ite_true,ite_false] at L h ⊢
    change ready B l (request v d D g p a n) at L
    rw [atRequest] at L
    obtain ⟨c,jl⟩ := L h depth wid
    refine ⟨row6.mpr ⟨c,e⟩,?_⟩
    exact jl

#print axioms step
end Aperture.PRA.Finite.Expr.Plain
