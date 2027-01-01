import OrdinalAnalysisAdaptersPAClockReflection436.FundParameter
import OrdinalAnalysisAdaptersPAClockReflection436.BoundedReceiptReach
import OrdinalAnalysisAdaptersPAClockReflection436.StepDownConstructors
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open Aperture.PRA.LiteralDiagonal.StepDown
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def fundProbePR :PR 3:=StepDown.nodePR .zero (.proj 0)
  (one second (two dataPR (.proj 0) (.proj 1))) (.proj 2) .zero .zero .zero
def fundProbe (a m n:M):M:=at3 fundProbePR a m n
theorem fundProbeExact (a m n:M):fundProbe a m n=StepDown.nodeM Z a (fundM a m) n Z Z Z := by
  unfold fundProbe fundProbePR at3
  simp only [StepDown.nodePRExact,Equations.zero,Equations.proj,oneE,twoE,gE]
  rfl
theorem fundProbeFields (a m n:M):topM (fundProbe a m n)=a∧bottomM (fundProbe a m n)=fundM a m∧baseM (fundProbe a m n)=n := by
  rw [fundProbeExact]
  obtain ⟨_,x,y,z,_⟩:=StepDown.nodeFields (Z:M) a (fundM a m) n Z Z Z
  exact ⟨x,y,z⟩
def fundReachIndex (t a m n:M):M:=hitWithin t (fundProbe a m n)
theorem fundReachIndexExact (t a m n i:M)(hi:i≤ₚt)(h:fundIter i a n=fundM a m):
    fundReachIndex t a m n≤ₚt∧fundIter (fundReachIndex t a m n) a n=fundM a m := by
  obtain ⟨ht,hb,hn⟩:=fundProbeFields a m n
  have ha:=hitWithinExact t (fundProbe a m n) i hi (by rw [ht,hb,hn];exact h)
  rw [ht,hb,hn] at ha
  exact ha

def fundParamReachCheck :PR 2:=
  let a:=one first (.proj 0)
  let t:=one second (.proj 0)
  let m:=one first (.proj 1)
  let n:=one second (.proj 1)
  let p:=three fundProbePR a m n
  let j:=two (selectWithin hitTest) t p
  chooseZero (three fundIterPR t a n)
    (ltIf t j .zero (two hitTest j p)) (constant 1)
theorem fundParamReachCheckExact (a t m n:M):at2 fundParamReachCheck (pairN a t) (pairN m n)=O↔
    fundIter t a n=Z→fundReachIndex t a m n≤ₚt∧fundIter (fundReachIndex t a m n) a n=fundM a m := by
  unfold fundParamReachCheck at2
  let v:=push (pairN a t) (push (pairN m n) Fin.elim0)
  change eval _ v=O↔_
  have va:eval (one first (.proj (0:Fin 2))) v=a:=by rw [oneE,Equations.proj,fE];exact fstPair _ _
  have vt:eval (one second (.proj (0:Fin 2))) v=t:=by rw [oneE,Equations.proj,gE];exact sndPair _ _
  have vm:eval (one first (.proj (1:Fin 2))) v=m:=by rw [oneE,Equations.proj,fE];exact fstPair _ _
  have vn:eval (one second (.proj (1:Fin 2))) v=n:=by rw [oneE,Equations.proj,gE];exact sndPair _ _
  have vp:eval (three fundProbePR (one first (.proj 0)) (one first (.proj 1)) (one second (.proj 1))) v=fundProbe a m n:=by rw [threeE,va,vm,vn];rfl
  have vj:eval (two (selectWithin hitTest) (one second (.proj 0)) (three fundProbePR (one first (.proj 0)) (one first (.proj 1)) (one second (.proj 1)))) v=fundReachIndex t a m n:=by rw [twoE,vt,vp];rfl
  rw [chooseE,threeE,vt,va,vn]
  change cond (fundIter t a n) _ _=O↔_
  by_cases term:fundIter t a n=Z
  · rw [term,condZ]
    by_cases ht:fundReachIndex t a m n≤ₚt
    · have ge:eval (two (selectWithin hitTest) (one second (.proj 0)) (three fundProbePR (one first (.proj 0)) (one first (.proj 1)) (one second (.proj 1)))) v≤ₚeval (one second (.proj 0)) v:=by rw [vj,vt];exact ht
      rw [ltIfNo _ _ _ _ _ ge,twoE,vj,vp,hitTestExact]
      obtain ⟨he,hb,hn⟩:=fundProbeFields a m n
      rw [he,hb,hn]
      change fundIter (fundReachIndex t a m n) a n=fundM a m↔_
      simp [term,ht]
    · have lt:eval (one second (.proj 0)) v<ₚeval (two (selectWithin hitTest) (one second (.proj 0)) (three fundProbePR (one first (.proj 0)) (one first (.proj 1)) (one second (.proj 1)))) v:=by rw [vj,vt];exact (leOrLt _ _).resolve_left ht
      rw [ltIfYes _ _ _ _ _ lt,Equations.zero]
      simp [term,ht,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
  · rw [condNZ term,constE];simp [term];rfl

private theorem smallerPair (a b u t:M)(ha:b<ₚa)(ht:u≤ₚt):pairN b u<ₚpairN a t := by
  rcases ltOrEq ht with lt|e
  · exact pairStrictBoth _ _ _ _ ha lt
  · rw [e];exact pairStrictLeft _ _ _ ha

theorem fundIterAfterStep (i a n:M):fundIter (S i) a n=fundIter i (fundM a n) n := by
  have e:=fundIterAdd (S Z) i a n
  rw [addSucc,addZero] at e
  have one:fundIter (S Z) a n=fundM a n:=by rw [fundIterSucc,fundIterZero]
  rw [one] at e
  exact e

/-- Actual parameter monotonicity in the relevant *reachability*
sense: given a terminal orbit at larger base n, any single smaller
base m fundamental step is visited along that orbit. -/
theorem fundParameterBoundedReach (a t m n:M)(hle:m≤ₚn)(term:fundIter t a n=Z):
    fundReachIndex t a m n≤ₚt∧fundIter (fundReachIndex t a m n) a n=fundM a m := by
  have all:∀ q:M,at2 fundParamReachCheck q (pairN m n)=O := by
    apply strongBool fundParamReachCheck (pairN m n)
    intro q ih
    let a:=F q;let t:=G q
    have eq:pairN a t=q:=decodePair _
    rw [←eq]
    apply (fundParamReachCheckExact a t m n).mpr
    intro term
    rcases splitWord a with az|⟨e,r,ac⟩
    · apply fundReachIndexExact t a m n Z (leZ _)
      rw [fundIterZero,az,fundZero]
    · have live:a≠Z:=by rw [ac];exact Equations.nz _
      have er:e<ₚa:=ac ▸ consHeadGrows e r
      have rr:r<ₚa:=ac ▸ consGrows e r
      by_cases rz:r=Z
      · have ae:a=consN e Z:=by rw [ac,rz]
        by_cases ez:e=Z
        · rcases casesZS t with tz|⟨u,tu⟩
          · rw [tz,fundIterZero] at term;contradiction
          · apply fundReachIndexExact t a m n O (tu ▸ leSucc (leZ _))
            change fundIter (S Z) a n=fundM a m
            rw [fundIterSucc,fundIterZero,ae,ez,fundOneParam,fundOneParam]
        · have indep:=fundParameterIndependent e m n
          by_cases sn:succM e n=Z
          · have tm:fundIter t (consN e Z) n=Z:=by rw [←ae];exact term
            have proj:=terminalOmegaProjects t e n tm
            let u:=headCount t e n
            have E:=(fundParamReachCheckExact e u m n).mp (ih _ (eq ▸ smallerPair _ _ _ _ er proj.1)) proj.2
            obtain ⟨i,hi,ht⟩:=omegaLiftBounded t (fundReachIndex u e m n) e (fundM e m) n tm E.2
            have fo:=firstFundZeroExact t _ _ tm
            apply fundReachIndexExact t a m n i (leTrans (leTrans (leStep _) hi) fo.1)
            rw [ae,ht,fundCons,ite_eq_left (show (Z:M)=Z from rfl),ite_eq_right ez,indep.1,sn,ite_eq_left (show (Z:M)=Z from rfl)]
          · have em:fundM e m=fundM e n:=indep.2 (fun h=>sn (indep.1.symm.trans h))
            have fm:fundM a m=copiesM (S m) (fundM e n) Z:=by
              rw [ae,fundCons,ite_eq_left (show (Z:M)=Z from rfl),ite_eq_right ez,indep.1,ite_eq_right sn,em]
            have fn:fundM a n=copiesM (S n) (fundM e n) Z:=by
              rw [ae,fundCons,ite_eq_left (show (Z:M)=Z from rfl),ite_eq_right ez,ite_eq_right sn]
            rcases casesZS t with tz|⟨u,tu⟩
            · rw [tz,fundIterZero] at term;contradiction
            · have tm:fundIter u (copiesM (S n) (fundM e n) Z) n=Z:=by rw [←fn,←fundIterAfterStep,←tu];exact term
              let p:=copiesM (S m) (fundM e n) Z
              let tail:=copiesM (n⊖ₚm) (fundM e n) Z
              have sum:m⊕ₚ(n⊖ₚm)=n:=invSub _ _ hle
              have ap:appendM p tail=copiesM (S n) (fundM e n) Z:=by
                dsimp [p,tail];rw [appendCopiesSelf,addComm,addSucc,sum]
              rw [←ap] at tm
              have termTail:=terminalAppendSuffix u p tail n tm
              obtain ⟨j,hj,he⟩:=fundIterPrefixReceipt u tail Z p n termTail
              apply fundReachIndexExact t a m n (S j) (tu ▸ leSucc hj)
              rw [fundIterAfterStep,fn,←ap,he,appendRightZero,fm]
      · have app:appendM (consN e Z) r=a:=by rw [appendCons,appendZero,ac]
        have tr:fundIter t r n=Z:=terminalAppendSuffix t _ _ n (app.symm ▸ term)
        have E:=(fundParamReachCheckExact r t m n).mp (ih _ (eq ▸ smallerPair _ _ _ _ rr (leR _))) tr
        obtain ⟨i,hi,h⟩:=fundIterPrefixReceipt (fundReachIndex t r m n) r (fundM r m) (consN e Z) n E.2
        apply fundReachIndexExact t a m n i (leTrans hi E.1)
        rw [←app,h,app,ac,appendCons,appendZero,fundCons,ite_eq_right rz]
  exact (fundParamReachCheckExact a t m n).mp (all _) term
#print axioms fundParameterBoundedReach
end Aperture.PRA.LiteralDiagonal.Model
