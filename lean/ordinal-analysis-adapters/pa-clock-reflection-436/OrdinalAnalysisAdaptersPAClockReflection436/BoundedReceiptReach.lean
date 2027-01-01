import OrdinalAnalysisAdaptersPAClockReflection436.OmegaTraceLift
import OrdinalAnalysisAdaptersPAClockReflection436.SameBaseTraceVerified
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open Aperture.PRA.Packed.BoundedGuard Aperture.Code.BoundedReceiptGuard
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def fullSameGuard :BoundedReceiptGuard:=
  .both (goodCNF topP) (.both (goodCNF bottomP)
    (.either fundG (.either
      (.both composeG (.both (.equal baseP (one baseP leftP)) (.equal baseP (one baseP rightP))))
      (.either prefixG omegaG))))
def fullSameAcceptPR :PR 1:=fullSameGuard.accepts
def fullSameAccept (p:M):Prop:=at1 fullSameAcceptPR p=O
theorem fullSameLocal (p:M):fullSameAccept p ↔
    validM (topM p)=O∧validM (bottomM p)=O∧
    ((tagM p=Z∧bottomM p=fundM (topM p) (baseM p))∨
     ((tagM p=O∧(leftM p<ₚp∧fullSameAccept (leftM p))∧(rightM p<ₚp∧fullSameAccept (rightM p))∧
       topM p=topM (leftM p)∧bottomM p=bottomM (rightM p)∧bottomM (leftM p)=topM (rightM p)∧
       baseM p=normMax (baseM (leftM p)) (baseM (rightM p)))∧
       baseM p=baseM (leftM p)∧baseM p=baseM (rightM p))∨
     (tagM p=lit 2∧(leftM p<ₚp∧fullSameAccept (leftM p))∧topM p=appendM (argM p) (topM (leftM p))∧
       bottomM p=appendM (argM p) (bottomM (leftM p))∧baseM p=baseM (leftM p))∨
     (tagM p=lit 3∧(leftM p<ₚp∧fullSameAccept (leftM p))∧topM p=consN (topM (leftM p)) Z∧
       bottomM p=consN (bottomM (leftM p)) Z∧baseM p=baseM (leftM p))) := by
  change accepted fullSameGuard p=O↔_
  rw [acceptsLocalModel]
  simp only [fullSameGuard,goodCNF,fundG,composeG,prefixG,omegaG,holdsM]
  unfold at1
  simp only [oneE,twoE,Equations.proj,constE,Equations.zero,fE,gE,normMaxExact,fundP,omegaP,incE,pairE]
  rfl

def hitTest :PR 2:=
  let p:=PR.proj (1:Fin 2)
  eqIf (three fundIterPR (.proj 0) (one topP p) (one baseP p)) (one bottomP p) (constant 1) .zero
def hitWithin (t p:M):M:=at2 (selectWithin hitTest) t p
theorem hitTestExact (i p:M):at2 hitTest i p=O↔fundIter i (topM p) (baseM p)=bottomM p := by
  unfold hitTest at2
  simp only [eqIfE',threeE,oneE,Equations.proj,constE,Equations.zero]
  change (if fundIter i (topM p) (baseM p)=bottomM p then O else Z)=O↔_
  split <;> simp_all [show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
theorem hitWithinExact (t p i:M)(hle:i≤ₚt)(h:fundIter i (topM p) (baseM p)=bottomM p):
    hitWithin t p≤ₚt∧fundIter (hitWithin t p) (topM p) (baseM p)=bottomM p := by
  have ok:at2 hitTest i p=O:=(hitTestExact _ _).mpr h
  have nz:selectedM hitTest (S t) p≠Z:=by
    intro z
    have no:earlierM hitTest (S t) p=Z:=(selectedInvariant hitTest p (S t)).1 z
    exact earlierRejects hitTest p i (S t) ok (leSucc hle) no
  have law:hitWithin t p=P (selectedM hitTest (S t) p):=by
    unfold hitWithin selectWithin at2 selectedM
    rw [oneE,twoE,incE,Equations.proj,Equations.proj]
    rfl
  have sel:at2 (leastAccept hitTest) (hitWithin t p) p=O:=by
    rw [law];exact (selectedInvariant hitTest p (S t)).2.2 nz
  change at2 (leastAccept hitTest) (hitWithin t p) p=O at sel
  obtain ⟨good,early⟩:=(leastAcceptModelLocal _ _ _).mp sel
  refine ⟨?_,(hitTestExact _ _).mp good⟩
  rcases leOrLt (hitWithin t p) t with e|e
  · exact e
  · exact False.elim (earlierRejects _ _ _ _ ok (leTrans (leSucc hle) e) early)

def terminalReachCheck :PR 1:=
  let p:=one first (.proj 0)
  let t:=one second (.proj 0)
  let j:=two (selectWithin hitTest) t p
  let a:=one topP p
  let n:=one baseP p
  eqIf (one fullSameAcceptPR p) (constant 1)
    (chooseZero (three fundIterPR t a n)
      (ltIf t j .zero (two hitTest j p)) (constant 1)) (constant 1)
theorem terminalReachExact (p t:M):at1 terminalReachCheck (pairN p t)=O↔
    fullSameAccept p→fundIter t (topM p) (baseM p)=Z→
    hitWithin t p≤ₚt∧fundIter (hitWithin t p) (topM p) (baseM p)=bottomM p := by
  unfold terminalReachCheck at1
  simp only [eqIfE',oneE,Equations.proj,fE,gE,constE,fstPair,sndPair]
  change (if at1 fullSameAcceptPR (F (pairN p t))=(O:M) then _ else O)=O↔_
  rw [fstPair]
  change (if fullSameAccept p then _ else (O:M))=O↔_
  -- expose the two model conditionals without evaluating PR syntax
  by_cases hp:fullSameAccept p
  · rw [ite_eq_left hp]
    have ee:eval (three fundIterPR (one second (.proj 0)) (one topP (one first (.proj 0))) (one baseP (one first (.proj 0)))) (push (pairN p t) Fin.elim0)=fundIter t (topM p) (baseM p):=by simp only [threeE,oneE,Equations.proj,fE,gE];change fundIter (G (pairN p t)) (topM (F (pairN p t))) (baseM (F (pairN p t)))=_;rw [fstPair,sndPair]
    rw [chooseE,ee]
    by_cases term:fundIter t (topM p) (baseM p)=Z
    · rw [term,condZ]
      let v:=push (pairN p t) Fin.elim0
      have et:eval (one second (.proj 0)) v=t:=by rw [oneE,Equations.proj,gE];exact sndPair _ _
      have ej:eval (two (selectWithin hitTest) (one second (.proj 0)) (one first (.proj 0))) v=hitWithin t p:=by simp only [twoE,oneE,Equations.proj,fE,gE];change hitWithin (G (pairN p t)) (F (pairN p t))=_;rw [fstPair,sndPair]
      by_cases ht:hitWithin t p≤ₚt
      · have ge:eval (two (selectWithin hitTest) (one second (.proj 0)) (one first (.proj 0))) v≤ₚeval (one second (.proj 0)) v:=by rw [ej,et];exact ht
        rw [ltIfNo _ _ _ _ _ ge,twoE,ej,oneE,Equations.proj,fE]
        change at2 hitTest (hitWithin t p) (F (pairN p t))=O↔_
        rw [fstPair,hitTestExact]
        simp [hp,term,ht]
      · have lt:eval (one second (.proj 0)) v<ₚeval (two (selectWithin hitTest) (one second (.proj 0)) (one first (.proj 0))) v:=by rw [ej,et];exact (leOrLt _ _).resolve_left ht
        rw [ltIfYes _ _ _ _ _ lt,Equations.zero]
        simp [hp,term,ht,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
    · rw [condNZ term,constE];simp [hp,term];rfl
  · rw [ite_eq_right hp];simp [hp]

private theorem smallerPair (p q u t:M)(hp:q<ₚp)(ht:u≤ₚt):pairN q u<ₚpairN p t := by
  rcases ltOrEq ht with lt|e
  · exact pairStrictBoth _ _ _ _ hp lt
  · rw [e];exact pairStrictLeft _ _ _ hp

/-- Uniform primitive-recursive bounded reachability for the full
same-parameter receipt syntax, conditional only on an actual supplied
terminal orbit of the top. Includes Omega lifting. -/
theorem fullSameBoundedReach (p t:M)(hp:fullSameAccept p)(term:fundIter t (topM p) (baseM p)=Z):
    hitWithin t p≤ₚt∧fundIter (hitWithin t p) (topM p) (baseM p)=bottomM p := by
  have all:∀ q:M,at1 terminalReachCheck q=O := by
    apply strongBool1
    intro q ih
    let p:=F q
    let t:=G q
    have eqq:pairN p t=q:=decodePair _
    rw [←eqq]
    apply (terminalReachExact p t).mpr
    intro hp term
    obtain ⟨_,_,rule⟩:=(fullSameLocal p).mp hp
    rcases rule with fund|cmp|pre|om
    · rcases casesZS t with hz|⟨u,hu⟩
      · have az:topM p=Z:=by rw [hz,fundIterZero] at term;exact term
        apply hitWithinExact t p Z (leZ _)
        rw [fundIterZero,fund.2,az,fundZero]
      · apply hitWithinExact t p O (hu ▸ leSucc (leZ _))
        change fundIter (S Z) (topM p) (baseM p)=bottomM p
        rw [fundIterSucc,fundIterZero,fund.2]
    · obtain ⟨⟨_,⟨hl,al⟩,⟨hr,ar⟩,ht,hb,hm,_⟩,el,er⟩:=cmp
      have termL:fundIter t (topM (leftM p)) (baseM (leftM p))=Z:=by rw [←ht,←el];exact term
      have L:=(terminalReachExact (leftM p) t).mp (ih _ (eqq ▸ smallerPair _ _ _ _ hl (leR _))) al termL
      let i:=hitWithin t (leftM p)
      let rest:=t⊖ₚi
      have E:i⊕ₚrest=t:=invSub _ _ L.1
      have restLe:rest≤ₚt:=by rw [←E];exact leParts' _ _
      have termR:fundIter rest (topM (rightM p)) (baseM (rightM p))=Z:=by
        rw [←er,←hm,←L.2,←el,←ht,←fundIterAdd,E];exact term
      have R:=(terminalReachExact (rightM p) rest).mp (ih _ (eqq ▸ smallerPair _ _ _ _ hr restLe)) ar termR
      let j:=hitWithin rest (rightM p)
      apply hitWithinExact t p (i⊕ₚj)
      · rw [←E];exact leAddLeft _ R.1
      · rw [fundIterAdd,ht,el,L.2,hm,←el,er,R.2,hb]
    · obtain ⟨_,⟨hl,al⟩,ht,hb,el⟩:=pre
      have termL:fundIter t (topM (leftM p)) (baseM (leftM p))=Z:=by
        by_contra live
        rw [ht,el,fundIterPrefixLive _ _ _ _ live] at term
        by_cases z:argM p=Z
        · rw [z,appendZero] at term;exact live term
        · exact appendNonempty _ _ z term
      have L:=(terminalReachExact (leftM p) t).mp (ih _ (eqq ▸ smallerPair _ _ _ _ hl (leR _))) al termL
      have H:=fundIterPrefixReceipt (hitWithin t (leftM p)) (topM (leftM p)) (bottomM (leftM p)) (argM p) (baseM (leftM p)) L.2
      obtain ⟨i,hi,eq⟩:=H
      apply hitWithinExact t p i (leTrans hi L.1)
      rw [ht,hb,el];exact eq
    · obtain ⟨_,⟨hl,al⟩,ht,hb,el⟩:=om
      have tm:fundIter t (consN (topM (leftM p)) Z) (baseM (leftM p))=Z:=by rw [←ht,←el];exact term
      have Pj:=terminalOmegaProjects _ _ _ tm
      let u:=headCount t (topM (leftM p)) (baseM (leftM p))
      have L:=(terminalReachExact (leftM p) u).mp (ih _ (eqq ▸ smallerPair _ _ _ _ hl Pj.1)) al Pj.2
      obtain ⟨i,hi,eq⟩:=omegaLiftBounded t (hitWithin u (leftM p)) (topM (leftM p)) (bottomM (leftM p)) (baseM (leftM p)) tm L.2
      have fo:=firstFundZeroExact t _ _ tm
      exact hitWithinExact t p i (leTrans (leTrans (leStep _) hi) fo.1) (by rw [ht,hb,el];exact eq)
  exact (terminalReachExact p t).mp (all _) hp term
#print axioms fullSameBoundedReach
end Aperture.PRA.LiteralDiagonal.StepDown
