import OrdinalAnalysisAdaptersPAClockReflection436.StepDownOrder
import OrdinalAnalysisAdaptersPAClockReflection436.FixedFundTrace
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

/-- Fixed-base step down without lifting through exponentiation:
composition requires both child parameters to equal the parent.
The row stores a success bit and an actual number of fundamental steps. -/
def traceStep : PR 2 :=
  let p:=PR.proj (0:Fin 2)
  let tab:=PR.proj (1:Fin 2)
  let t:=one tagP p
  let l:=one leftP p
  let r:=one rightP p
  let L:=lookupPrev tab p l
  let R:=lookupPrev tab p r
  let len:=one second L
  let base:=one baseP p
  let childBase:=one baseP l
  let zeroLen:=two (selectWithin zeroFundTest) len (pair (one topP l) base)
  chooseZero t (pair (constant 1) (constant 1))
    (ltIf l p
      (chooseZero (one first L) .zero
        (eqIf base childBase
          (eqIf t (constant 1)
            (ltIf r p
              (chooseZero (one first R) .zero
                (eqIf base (one baseP r) (pair (constant 1) (add len (one second R))) .zero))
              .zero)
            (eqIf t (constant 2)
              (pair (constant 1) (chooseZero (one bottomP l) zeroLen len)) .zero))
          .zero))
      .zero)
def tracePR : PR 1:=coursePR traceStep
def traceM (p:M):M:=at1 tracePR p
def hasTrace (p:M):Prop:=F (traceM p)=O
def traceLen (p:M):M:=G (traceM p)
private theorem traceUnfold (p:M):traceM p=at2 traceStep p (at1 (tablePR traceStep) p):=courseExact _ _
theorem fundTrace (p:M)(h:tagM p=Z):traceM p=pairN O O := by
  rw [traceUnfold]
  unfold traceStep at2
  rw [chooseE,oneE,Equations.proj]
  change cond (tagM p) _ _=_
  rw [h,condZ,pairE,constE];rfl
theorem childTraceRead (p k:M)(hk:k<ₚp) (which:PR 2)
    (he:eval which (push p (push (at1 (tablePR traceStep) p) Fin.elim0))=k):
    eval (lookupPrev (.proj 1) (.proj 0) which) (push p (push (at1 (tablePR traceStep) p) Fin.elim0))=traceM k := by
  rw [lookupValue _ _ _ _ traceStep]
  · rw [he];rfl
  · rw [Equations.proj,Equations.proj];rfl
  · rw [he,Equations.proj];exact hk

private theorem traceProj (p:M)(f:PR 1):
    eval (one f (.proj (0:Fin 2))) (push p (push (at1 (tablePR traceStep) p) Fin.elim0))=at1 f p := by rw [oneE,Equations.proj];rfl

theorem composeTrace (p:M)(tag:tagM p=O)(hl:leftM p<ₚp)(hr:rightM p<ₚp)
    (al:hasTrace (leftM p))(ar:hasTrace (rightM p))
    (el:baseM p=baseM (leftM p))(er:baseM p=baseM (rightM p)):
    traceM p=pairN O (traceLen (leftM p)⊕ₚtraceLen (rightM p)) := by
  rw [traceUnfold]
  let v:=push p (push (at1 (tablePR traceStep) p) Fin.elim0)
  change eval traceStep v=_
  have ep:eval (PR.proj 0) v=p:=by rw [Equations.proj];rfl
  have elp:eval (one leftP (.proj 0)) v=leftM p:=traceProj p _
  have erp:eval (one rightP (.proj 0)) v=rightM p:=traceProj p _
  have elr:=childTraceRead p (leftM p) hl (one leftP (.proj 0)) elp
  have err:=childTraceRead p (rightM p) hr (one rightP (.proj 0)) erp
  have ltL:eval (one leftP (.proj 0)) v<ₚeval (PR.proj 0) v:=by rw [elp,ep];exact hl
  have ltR:eval (one rightP (.proj 0)) v<ₚeval (PR.proj 0) v:=by rw [erp,ep];exact hr
  unfold traceStep
  change at1 tagP p=_ at tag
  rw [chooseE,traceProj,tag,condNZ (show (O:M)≠Z from Equations.nz _),ltIfYes _ _ _ _ _ ltL]
  rw [chooseE,oneE,fE,elr]
  change cond (F (traceM (leftM p))) _ _=_
  rw [al,condNZ (show (O:M)≠Z from Equations.nz _),eqIfE',traceProj,oneE,elp]
  change (if baseM p=baseM (leftM p) then _ else _)=_
  rw [ite_eq_left el,eqIfE',traceProj,tag,constE,ite_eq_left (show (O:M)=lit 1 from rfl),ltIfYes _ _ _ _ _ ltR]
  rw [chooseE,oneE,fE,err]
  change cond (F (traceM (rightM p))) _ _=_
  rw [ar,condNZ (show (O:M)≠Z from Equations.nz _),eqIfE',traceProj,oneE,erp]
  change (if baseM p=baseM (rightM p) then _ else _)=_
  rw [ite_eq_left er,pairE,constE,addE,oneE,oneE,gE,gE,elr,err]
  rfl

theorem prefixTrace (p:M)(tag:tagM p=lit 2)(hl:leftM p<ₚp)
    (al:hasTrace (leftM p))(el:baseM p=baseM (leftM p)):
    traceM p=pairN O (if bottomM (leftM p)=Z then firstFundZero (traceLen (leftM p)) (topM (leftM p)) (baseM p) else traceLen (leftM p)) := by
  rw [traceUnfold]
  let v:=push p (push (at1 (tablePR traceStep) p) Fin.elim0)
  change eval traceStep v=_
  have ep:eval (PR.proj 0) v=p:=by rw [Equations.proj];rfl
  have elp:eval (one leftP (.proj 0)) v=leftM p:=traceProj p _
  have elr:=childTraceRead p (leftM p) hl (one leftP (.proj 0)) elp
  have ltL:eval (one leftP (.proj 0)) v<ₚeval (PR.proj 0) v:=by rw [elp,ep];exact hl
  unfold traceStep
  change at1 tagP p=_ at tag
  rw [chooseE,traceProj,tag,condNZ (show (lit 2:M)≠Z from Equations.nz _),ltIfYes _ _ _ _ _ ltL]
  rw [chooseE,oneE,fE,elr]
  change cond (F (traceM (leftM p))) _ _=_
  rw [al,condNZ (show (O:M)≠Z from Equations.nz _),eqIfE',traceProj,oneE,elp]
  change (if baseM p=baseM (leftM p) then _ else _)=_
  rw [ite_eq_left el,eqIfE',traceProj,tag,constE,ite_eq_right (fun e=>by have h:=litInjective 2 1 e;contradiction),
    eqIfE',traceProj,tag,constE,ite_eq_left rfl,pairE,constE,chooseE,oneE,elp]
  change pairN O (cond (bottomM (leftM p)) _ _) = _
  by_cases h:bottomM (leftM p)=Z
  · rw [h,condZ,ite_eq_left (show (Z:M)=Z from rfl),twoE,oneE,gE,elr,pairE,oneE,elp,traceProj];rfl
  · rw [condNZ h,ite_eq_right h,oneE,gE,elr];rfl

/-- Exact canonical prefix length (rather than a nonconstructive
existential), including the stopping-at-first-zero case. -/
theorem prefixCanonicalLen (t a b p n:M)(h:fundIter t a n=b):
    fundIter (if b=Z then firstFundZero t a n else t) (appendM p a) n=appendM p b := by
  by_cases bz:b=Z
  · rw [bz] at h ⊢
    rw [ite_eq_left (show (Z:M)=Z from rfl)]
    have e:=firstFundZeroExact t a n h
    dsimp only at e
    rcases casesZS (firstFundZero t a n) with z|⟨i,z⟩
    · have az:a=Z:=by rw [z,fundIterZero] at e;exact e.2.1
      rw [z,fundIterZero,az]
    · have live:=e.2.2 i (z ▸ leR _)
      have hz:fundIter (S i) a n=Z:=z ▸ e.2.1
      rw [z,fundIterSucc,fundIterPrefixLive _ _ _ _ live,fundAppend _ _ _ live,←fundIterSucc,hz]
  · rw [ite_eq_right bz,fundIterPrefixLive _ _ _ _ (h ▸ bz),h]

def traceCorrect (p:M):Prop:=hasTrace p∧fundIter (traceLen p) (topM p) (baseM p)=bottomM p
theorem fundTraceCorrect (p:M)(tag:tagM p=Z)(bottom:bottomM p=fundM (topM p) (baseM p)):traceCorrect p := by
  have h:=fundTrace p tag
  unfold traceCorrect hasTrace traceLen
  rw [h,fstPair,sndPair]
  change O=O∧fundIter (S Z) (topM p) (baseM p)=bottomM p
  rw [fundIterSucc,fundIterZero]
  exact ⟨rfl,bottom.symm⟩
theorem composeTraceCorrect (p:M)(tag:tagM p=O)(hl:leftM p<ₚp)(hr:rightM p<ₚp)
    (al:traceCorrect (leftM p))(ar:traceCorrect (rightM p))
    (el:baseM p=baseM (leftM p))(er:baseM p=baseM (rightM p))
    (ht:topM p=topM (leftM p))(hb:bottomM p=bottomM (rightM p))
    (hm:bottomM (leftM p)=topM (rightM p)):traceCorrect p := by
  have h:=composeTrace p tag hl hr al.1 ar.1 el er
  unfold traceCorrect hasTrace traceLen
  rw [h,fstPair,sndPair,ht,hb,fundIterAdd]
  have hL:=al.2
  have hR:=ar.2
  rw [el,hL,hm,←el,er,hR]
  exact ⟨rfl,rfl⟩
theorem prefixTraceCorrect (p:M)(tag:tagM p=lit 2)(hl:leftM p<ₚp)
    (al:traceCorrect (leftM p))(el:baseM p=baseM (leftM p))
    (ht:topM p=appendM (argM p) (topM (leftM p)))
    (hb:bottomM p=appendM (argM p) (bottomM (leftM p))):traceCorrect p := by
  have h:=prefixTrace p tag hl al.1 el
  unfold traceCorrect hasTrace traceLen
  rw [h,fstPair,sndPair,ht,hb,el]
  exact ⟨rfl,prefixCanonicalLen _ _ _ _ _ al.2⟩
#print axioms composeTraceCorrect
#print axioms prefixTraceCorrect
end Aperture.PRA.LiteralDiagonal.StepDown
