import OrdinalAnalysisAdaptersPAClockReflection436.FundParameterReach
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

/-- Rebase a reachability *probe*, not a purported accepted derivation.
The original receipt and its admitted base are retained separately. -/
def rebasePR :PR 2:=nodePR .zero (one topP (.proj 0)) (one bottomP (.proj 0)) (.proj 1) .zero .zero .zero
def rebase (p n:M):M:=at2 rebasePR p n
theorem rebaseFields (p n:M):topM (rebase p n)=topM p∧bottomM (rebase p n)=bottomM p∧baseM (rebase p n)=n := by
  have e:rebase p n=nodeM Z (topM p) (bottomM p) n Z Z Z:=by
    unfold rebase rebasePR at2
    simp only [nodePRExact,Equations.zero,Equations.proj,oneE];rfl
  rw [e]
  obtain ⟨_,x,y,z,_⟩:=nodeFields (Z:M) (topM p) (bottomM p) n Z Z Z
  exact ⟨x,y,z⟩
def reachAt (t p n:M):M:=hitWithin t (rebase p n)
theorem reachAtWitness (t p n i:M)(hi:i≤ₚt)(h:fundIter i (topM p) n=bottomM p):
    reachAt t p n≤ₚt∧fundIter (reachAt t p n) (topM p) n=bottomM p := by
  obtain ⟨ht,hb,hn⟩:=rebaseFields p n
  have ha:=hitWithinExact t (rebase p n) i hi (by rw [ht,hb,hn];exact h)
  rw [ht,hb,hn] at ha
  exact ha

def variableReachCheck :PR 2:=
  let p:=one first (.proj 0)
  let t:=one second (.proj 0)
  let n:=PR.proj (1:Fin 2)
  let p':=two rebasePR p n
  let j:=two (selectWithin hitTest) t p'
  eqIf (one stepAcceptPR p) (constant 1)
    (ltIf n (one baseP p) (constant 1)
      (chooseZero (three fundIterPR t (one topP p) n)
        (ltIf t j .zero (two hitTest j p')) (constant 1))) (constant 1)
theorem variableReachExact (p t n:M):at2 variableReachCheck (pairN p t) n=O↔
    stepAccept p→baseM p≤ₚn→fundIter t (topM p) n=Z→
    reachAt t p n≤ₚt∧fundIter (reachAt t p n) (topM p) n=bottomM p := by
  unfold variableReachCheck at2
  let v:=push (pairN p t) (push n Fin.elim0)
  change eval _ v=O↔_
  have vp:eval (one first (.proj (0:Fin 2))) v=p:=by rw [oneE,Equations.proj,fE];exact fstPair _ _
  have vt:eval (one second (.proj (0:Fin 2))) v=t:=by rw [oneE,Equations.proj,gE];exact sndPair _ _
  have vn:eval (PR.proj (1:Fin 2)) v=n:=by rw [Equations.proj];rfl
  have vb:eval (one baseP (one first (.proj 0))) v=baseM p:=by rw [oneE,vp];rfl
  have vh:eval (one topP (one first (.proj 0))) v=topM p:=by rw [oneE,vp];rfl
  have vr:eval (two rebasePR (one first (.proj 0)) (.proj 1)) v=rebase p n:=by rw [twoE,vp,vn];rfl
  have vj:eval (two (selectWithin hitTest) (one second (.proj 0)) (two rebasePR (one first (.proj 0)) (.proj 1))) v=reachAt t p n:=by rw [twoE,vt,vr];rfl
  rw [eqIfE',oneE,vp,constE]
  change (if stepAccept p then _ else _)=O↔_
  by_cases hp:stepAccept p
  · rw [ite_eq_left hp]
    by_cases le:baseM p≤ₚn
    · have ge:eval (one baseP (one first (.proj 0))) v≤ₚeval (PR.proj 1) v:=by rw [vb,vn];exact le
      rw [ltIfNo _ _ _ _ _ ge,chooseE,threeE,vt,vh,vn]
      change cond (fundIter t (topM p) n) _ _=O↔_
      by_cases term:fundIter t (topM p) n=Z
      · rw [term,condZ]
        by_cases ht:reachAt t p n≤ₚt
        · have ge':eval (two (selectWithin hitTest) (one second (.proj 0)) (two rebasePR (one first (.proj 0)) (.proj 1))) v≤ₚeval (one second (.proj 0)) v:=by rw [vj,vt];exact ht
          rw [ltIfNo _ _ _ _ _ ge',twoE,vj,vr,hitTestExact]
          obtain ⟨x,y,z⟩:=rebaseFields p n
          rw [x,y,z]
          simp [hp,le,term,ht]
        · have lt:eval (one second (.proj 0)) v<ₚeval (two (selectWithin hitTest) (one second (.proj 0)) (two rebasePR (one first (.proj 0)) (.proj 1))) v:=by rw [vj,vt];exact (leOrLt _ _).resolve_left ht
          rw [ltIfYes _ _ _ _ _ lt,Equations.zero]
          simp [hp,le,term,ht,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
      · rw [condNZ term,constE];simp [hp,le,term];rfl
    · have lt:eval (PR.proj 1) v<ₚeval (one baseP (one first (.proj 0))) v:=by rw [vb,vn];exact (leOrLt _ _).resolve_left le
      rw [ltIfYes _ _ _ _ _ lt,constE];simp [hp,le];rfl
  · rw [ite_eq_right hp];simp [hp];rfl

private theorem smallerPair (p q u t:M)(hp:q<ₚp)(ht:u≤ₚt):pairN q u<ₚpairN p t := by
  rcases ltOrEq ht with lt|e
  · exact pairStrictBoth _ _ _ _ hp lt
  · rw [e];exact pairStrictLeft _ _ _ hp

/-- Every accepted receipt in the full literal Fund/Compose/Prefix/Omega
syntax has an actual primitive-recursive bounded hit at any larger fixed
base, whenever the top has a supplied terminal orbit there. The original
base annotation may vary at children. -/
theorem variableBaseBoundedReach (p t n:M)(hp:stepAccept p)(le:baseM p≤ₚn)(term:fundIter t (topM p) n=Z):
    reachAt t p n≤ₚt∧fundIter (reachAt t p n) (topM p) n=bottomM p := by
  have all:∀ q:M,at2 variableReachCheck q n=O := by
    apply strongBool variableReachCheck n
    intro q ih
    let p:=F q;let t:=G q
    have eq:pairN p t=q:=decodePair _
    rw [←eq]
    apply (variableReachExact p t n).mpr
    intro hp le term
    obtain ⟨_,_,rule⟩:=(stepLocal p).mp hp
    rcases rule with fund|cmp|pre|om
    · have h:=fundParameterBoundedReach (topM p) t (baseM p) n le term
      exact reachAtWitness t p n _ h.1 (h.2.trans fund.2.symm)
    · obtain ⟨_,⟨hl,al⟩,⟨hr,ar⟩,ht,hb,hm,em⟩:=cmp
      have ll:baseM (leftM p)≤ₚn∧baseM (rightM p)≤ₚn:=by rw [em] at le;exact (normMaxLe _ _ _).mp le
      have termL:fundIter t (topM (leftM p)) n=Z:=by rw [←ht];exact term
      have L:=(variableReachExact (leftM p) t n).mp (ih _ (eq ▸ smallerPair _ _ _ _ hl (leR _))) al ll.1 termL
      let i:=reachAt t (leftM p) n
      let rest:=t⊖ₚi
      have E:i⊕ₚrest=t:=invSub _ _ L.1
      have restLe:rest≤ₚt:=by rw [←E];exact leParts' _ _
      have termR:fundIter rest (topM (rightM p)) n=Z:=by rw [←hm,←L.2,←ht,←fundIterAdd,E];exact term
      have R:=(variableReachExact (rightM p) rest n).mp (ih _ (eq ▸ smallerPair _ _ _ _ hr restLe)) ar ll.2 termR
      let j:=reachAt rest (rightM p) n
      apply reachAtWitness t p n (i⊕ₚj)
      · rw [←E];exact leAddLeft _ R.1
      · rw [fundIterAdd,ht,L.2,hm,R.2,hb]
    · obtain ⟨_,⟨hl,al⟩,ht,hb,el⟩:=pre
      have termL:fundIter t (topM (leftM p)) n=Z:=by rw [ht] at term;exact terminalAppendSuffix _ _ _ _ term
      have L:=(variableReachExact (leftM p) t n).mp (ih _ (eq ▸ smallerPair _ _ _ _ hl (leR _))) al (el ▸ le) termL
      obtain ⟨i,hi,h⟩:=fundIterPrefixReceipt (reachAt t (leftM p) n) (topM (leftM p)) (bottomM (leftM p)) (argM p) n L.2
      apply reachAtWitness t p n i (leTrans hi L.1)
      rw [ht,hb];exact h
    · obtain ⟨_,⟨hl,al⟩,ht,hb,el⟩:=om
      have tm:fundIter t (consN (topM (leftM p)) Z) n=Z:=by rw [←ht];exact term
      have Pj:=terminalOmegaProjects _ _ _ tm
      let u:=headCount t (topM (leftM p)) n
      have L:=(variableReachExact (leftM p) u n).mp (ih _ (eq ▸ smallerPair _ _ _ _ hl Pj.1)) al (el ▸ le) Pj.2
      obtain ⟨i,hi,ex⟩:=omegaLiftBounded t (reachAt u (leftM p) n) (topM (leftM p)) (bottomM (leftM p)) n tm L.2
      have fo:=firstFundZeroExact t _ _ tm
      exact reachAtWitness t p n i (leTrans (leTrans (leStep _) hi) fo.1) (by rw [ht,hb];exact ex)
  exact (variableReachExact p t n).mp (all _) hp le term
#print axioms variableBaseBoundedReach
end Aperture.PRA.LiteralDiagonal.StepDown
