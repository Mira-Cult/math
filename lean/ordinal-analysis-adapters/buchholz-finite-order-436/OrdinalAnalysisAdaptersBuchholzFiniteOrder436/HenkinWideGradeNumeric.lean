import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinWideGradeParameter
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.FlatClockNumeric
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinMasterCutCapability
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open scoped Classical Aperture.PRA.Packed
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinNumericRecursion
open HenkinCollapseWellFounded HenkinCollapseInsertion
open FiniteOrderAnalysis.HenkinPRAModel FiniteOrderAnalysis.HenkinCollapseNumericRules
open ClassicalBuchholz.FullObject.Compare
open Aperture.PRA (at2 at3)
open ClassicalBuchholz.FullNumeric.ModelSyntax (threeE)
open ParameterFreeReaders.Buchholz (three)
open FiniteOrderAnalysis.HenkinDecoratedWords
open FiniteOrderAnalysis.HenkinWordOrder
open ClassicalBuchholz.DecoratedWordNumeric
noncomputable section
variable {B : Base}

open Aperture.Code in
def wideHistoryValid (g : Nat) (r : PR 3) : PR 3 :=
  let p : PR 3:=.proj 0
  let d : PR 3:=.proj 1
  let w : PR 3:=.proj 2
  eqIf (two (allIncreasingPR r) p w) (inc .zero)
    (one (Aperture.Graded.Wide.legalCode g) (inc (pair d (two digitPR .zero w)))) .zero

open Aperture.Code in
def widePayloadValid (g : Nat) (r : PR 3) : PR 3 :=
  let p : PR 3:=.proj 0
  let d : PR 3:=.proj 1
  let t : PR 3:=.proj 2
  let i:=one first t
  let w:=one second t
  eqIf i .zero (three (wideHistoryValid g r) p d w)
    (eqIf i (constant 1) (eqIf w .zero (inc .zero) .zero) .zero)

open Aperture.Code in
def gradeValid (g : Nat) (r : PR 3) : PR 2 :=
  let p : PR 2:=.proj 0
  let t : PR 2:=.proj 1
  three (widePayloadValid g r) p (one first t) (one second t)

namespace Codes
def flatGradeBlocks (g : Nat) : Codes :=
  ⟨indexSupport flatPayload.support,gradeValid g,fun r=>indexBefore (flatPayload.before r)⟩
def flatGrade (g : Nat) : Codes := sum omega (flatGradeBlocks g)
def combinedGrade (g : Nat) : Codes := prefixed U (flatGrade g)
def gradeComparator (g : Nat) : PR 2 := finalPR (rule (combinedGrade g))
end Codes

open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows in
theorem indexSupportEval (s : PR 2) (a t : Q B) :
    at2 (indexSupport s) a t=at2 s a (right t) := by
  unfold at2 indexSupport
  simp only [twoE,oneE,gE,Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 2)=Fin.succ 0 by rfl]
  rfl

open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows in
theorem indexBeforeEval (r : PR 3) (p t u : Q B) :
    at3 (indexBefore r) p t u=if left t<left u then O
      else if left t=left u then at3 r p (right t) (right u) else 0 := by
  unfold indexBefore at3
  rw [ClassicalBuchholz.RelativeNumeric.ModelSyntax.ltIfM]
  simp only [eqIfE',Equations.zero,threeE,oneE,fE,gE,Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,
    incE,packedLT,succExact,zeroExact]
  have e:(O:Q B)=Numerics.S 0:=by unfold O;rw [succExact,zeroExact]
  rw [e]
  rfl

theorem wideLegalBit (g : Nat) (d w : Q B) : Glass.valid g (push d w)↔
    one (Aperture.Graded.Wide.legalCode g) (push d w)=Numerics.S 0 := by
  unfold Glass.valid
  rw [one,Aperture.Graded.Wide.legalCode,choose,evProj,slot0,ite_eq_right (push_ne _ _),
    Aperture.Graded.Wide.accept,evOne,live,evTwo]
  simp only [evPair,evInc,evHd,evTl,evConst,evProj,slot0,head_push,tail_push]
  change (if finish (Aperture.Graded.Wide.kernel g) w (Glass.start d)=0 then 0 else Numerics.S 0)≠0↔(if finish (Aperture.Graded.Wide.kernel g) w (Glass.start d)=0 then 0 else Numerics.S 0)=Numerics.S 0
  by_cases h:finish (Aperture.Graded.Wide.kernel g) w (Glass.start d)=0 <;> simp [h,S_ne_zero,Ne.symm (S_ne_zero (0:Q B))]

open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows in
theorem packedPairModel (a b : Q B) : pairN a b=Numerics.encode a b := by
  have e : at2 (Aperture.Code.pair (.proj 0) (.proj 1)) a b=pairN a b := by
    unfold at2
    rw [pairE,Equations.proj,Equations.proj]
    rfl
  rw [←e]
  change Numerics.two (Aperture.Code.pair (.proj 0) (.proj 1)) a b=_
  rw [Numerics.two,evPair,evProj,evProj,slot0,slot1]

open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows in
theorem wideHistoryValidEval (g : Nat) (r : PR 3) (p d w : Q B) :
    at3 (wideHistoryValid g r) p d w=
      if ModelSyntax.allIncreasing r p w=O then
        Numerics.one (Aperture.Graded.Wide.legalCode g) (Numerics.push d (ModelSyntax.digit w)) else 0 := by
  unfold at3 wideHistoryValid
  simp only [eqIfE',Equations.zero,twoE,oneE,Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 3)=Fin.succ 0 by rfl,
    show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,incE,pairE,succExact,zeroExact]
  have ha : at2 (allIncreasingPR r) p w=ModelSyntax.allIncreasing r p w := rfl
  have hd : at2 digitPR (0:Q B) w=ModelSyntax.digit w := by rw [←zeroExact B];rfl
  have e:(O:Q B)=Numerics.S 0:=by unfold O;rw [succExact,zeroExact]
  rw [ha,hd,packedPairModel,←e]
  rfl

open Aperture.PRA in
theorem wideHistoryValidExact (M : Membership B) (D : DigitMap B) (g : Nat) (bound : g+3≤B.level)
    (r : PR 3) (H : Nat) (p d w : Q B)
    (hb : ∀ a b,BaseRel (B:=B) H a b↔at3 r p a b=O) :
    (wideHistoryFiber M D g bound d).valid H w↔at3 (wideHistoryValid g r) p d w=O := by
  have hD:=digitExact D w
  have e : (∃ a,D.val w a∧Glass.valid g (Numerics.push d a))↔Glass.valid g (Numerics.push d (ModelSyntax.digit w)) := by
    constructor
    · rintro ⟨a,ha,h⟩;exact (D.unique w a _ ha hD) ▸ h
    · intro h;exact ⟨_,hD,h⟩
  change History.valid M D (widePolicy g d bound) H w↔_
  unfold History.valid
  rw [allIncreasingExactPR M r H p hb]
  change (ModelSyntax.allIncreasing r p w=O∧∃ a,D.val w a∧Glass.valid g (Numerics.push d a))↔_
  rw [e,wideLegalBit,wideHistoryValidEval]
  have eo:(O:Q B)=Numerics.S 0:=by unfold O;rw [succExact,zeroExact]
  by_cases h:ModelSyntax.allIncreasing r p w=O
  · rw [ite_eq_left h]
    simp only [h,true_and,eo]
  · rw [ite_eq_right h]
    exact ⟨fun e=>False.elim (h e.1),fun e=>False.elim ((Ne.symm (S_ne_zero (0:Q B))) (e.trans eo))⟩

open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows in
theorem widePayloadValidEval (g : Nat) (r : PR 3) (p d t : Q B) :
    at3 (widePayloadValid g r) p d t=
      if left t=0 then at3 (wideHistoryValid g r) p d (right t)
      else if left t=Numerics.S 0 then if right t=0 then O else 0 else 0 := by
  unfold at3 widePayloadValid
  simp only [eqIfE',Equations.zero,threeE,oneE,fE,gE,Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,
    constE,Aperture.PRA.lit,incE,succExact,zeroExact]
  have eo:(O:Q B)=Numerics.S 0:=by unfold O;rw [succExact,zeroExact]
  rw [eo]
  rfl

open Aperture.PRA in
theorem widePayloadValidExact (M : Membership B) (D : DigitMap B) (g : Nat) (bound : g+3≤B.level)
    (r : PR 3) (H : Nat) (p d t : Q B)
    (hb : ∀ a b,BaseRel (B:=B) H a b↔at3 r p a b=O) :
    (widePayloadFiber M D g bound d).valid H t↔at3 (widePayloadValid g r) p d t=O := by
  rw [widePayloadValidEval]
  change PrefixSum.valid (wideHistoryFiber M D g bound d) (Parameter.empty B) H t↔_
  unfold PrefixSum.valid
  have nz:(0:Q B)≠O:=by unfold O;rw [succExact,zeroExact];exact (S_ne_zero _).symm
  by_cases h:left t=0
  · simp [h,wideHistoryValidExact M D g bound r H p d _ hb,Ne.symm (PrefixSum.z1 (B:=B)),Ne.symm (PrefixSum.s0 (B:=B))]
  · by_cases e:left t=Numerics.S 0
    · by_cases v:right t=0 <;> simp [h,e,v,nz,Ne.symm (PrefixSum.s1 (B:=B))]
    · simp [h,e,nz,Parameter.empty,Parameter.numeric]

open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows in
theorem gradeValidEval (g : Nat) (r : PR 3) (p t : Q B) :
    at2 (gradeValid g r) p t=at3 (widePayloadValid g r) p (left t) (right t) := by
  unfold at2 gradeValid
  simp only [threeE,oneE,fE,gE,Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 2)=Fin.succ 0 by rfl]
  rfl

def wideGradeBlocksNumeric (g : Nat) (bound : g+3≤B.level) :
    NumericInterpretation ((wideFamily (wideMembership B) (wideDigits B) g bound).parameter) where
  supportCode:=indexSupport Codes.flatPayload.support
  validCode:=gradeValid g
  beforeCode:=fun r=>indexBefore (Codes.flatPayload.before r)
  supportExact:=by
    intro a t
    rw [indexSupportEval]
    change (widePayloadFiber (wideMembership B) (wideDigits B) g bound (left t)).support a (right t)↔_
    let C:=prefixSum (HenkinDecoratedWords.historyNumeric (wideMembership B) (wideDigits B) 0 0 (by omega)) (empty B)
    exact C.supportExact a (right t)
  supportBound:=by
    intro a t h
    change (widePayloadFiber (wideMembership B) (wideDigits B) g bound (left t)).support a (right t) at h
    let C:=prefixSum (HenkinDecoratedWords.historyNumeric (wideMembership B) (wideDigits B) 0 0 (by omega)) (empty B)
    exact Numerics.le_trans (C.supportBound a (right t) h) (ExposureTables.rightLe t)
  validExact:=by
    intro r H p lin eq t
    rw [gradeValidEval]
    exact widePayloadValidExact (wideMembership B) (wideDigits B) g bound r H p (left t) (right t) eq
  beforeExact:=by
    intro r H p lin eq t u
    rw [indexBeforeEval]
    change left t<left u∨left t=left u∧(widePayloadFiber (wideMembership B) (wideDigits B) g bound (left t)).before H (right t) (right u)↔_
    let C:=prefixSum (HenkinDecoratedWords.historyNumeric (wideMembership B) (wideDigits B) 0 0 (by omega)) (empty B)
    have nz:(0:Q B)≠Aperture.PRA.O:=by unfold Aperture.PRA.O;rw [succExact,zeroExact];exact (S_ne_zero _).symm
    by_cases h:left t<left u
    · simp [h]
    · by_cases e:left t=left u
      · rw [ite_eq_right h,ite_eq_left e]
        change _↔at3 (C.beforeCode r) p (right t) (right u)=Aperture.PRA.O
        rw [←C.beforeExact r H p lin eq]
        simp only [h,false_or,e,true_and,Numerics.not_lt (Numerics.le_refl (left u))]
        rfl
      · simp [h,e,nz]

def wideGradeNumeric (g : Nat) (bound : g+3≤B.level) : NumericInterpretation (wideGradeParameter g bound) :=
  sum (omega B) (wideGradeBlocksNumeric g bound)
theorem wideGradeCodes (g : Nat) (bound : g+3≤B.level) : codes (wideGradeNumeric g bound)=Codes.flatGrade g := rfl

def combinedGradeNumeric (T : ExposureTables B) (K : (boundSpec B).Scan) (E : (extSpec B).Scan)
    (g : Nat) (bound : g+3≤B.level) := prefixSum (Literal.uNumeric T K E) (wideGradeNumeric g bound)
theorem combinedGradeCodes (T : ExposureTables B) (K : (boundSpec B).Scan) (E : (extSpec B).Scan)
    (g : Nat) (bound : g+3≤B.level) : codes (combinedGradeNumeric T K E g bound)=Codes.combinedGrade g := rfl

theorem combinedGradeNoBad (g : Nat) (bound : g+3≤B.level) :
    NoBad B (FiniteOrderAnalysis.HenkinOrderProduct.below (Codes.gradeComparator g)) := by
  let T : ExposureTables B := ⟨Classical.choice ((childrenSpec B).existsScan),
    Classical.choice ((exposureSpec B).existsScan),Classical.choice ((generatorSpec B).existsScan)⟩
  let K:=Classical.choice ((boundSpec B).existsScan)
  let E:=Classical.choice ((extSpec B).existsScan)
  let C:=combinedGradeNumeric T K E g bound
  have eq : C.codeRule=Codes.rule (Codes.combinedGrade g) := by
    change Codes.rule (codes C)=_
    rw [combinedGradeCodes]
  have h:=finalNoBad C
  rw [eq] at h
  exact h

theorem combinedGradeStock (g k : Nat) (bound : g+3≤k) :
    ∃ q : Pf,infer (Ctx.empty k) q=some ⟨[],[WO (formula (Codes.gradeComparator g))]⟩ := by
  have hk:2≤k:=by omega
  exact noBadStock hk _ (fun M=>combinedGradeNoBad (B:=⟨k,hk,M⟩) g bound)

def gradeObjectWF (g k : Nat) (bound : g+3≤k) :=
  codeObjectWF (Codes.gradeComparator g) k (combinedGradeStock g k bound)

namespace Host
open FiniteOrderAnalysis.HenkinStandardNumerals
theorem combinedGradeGrammar (g : Nat) : Grammar (Codes.combinedGrade g) := by
  let M:=Classical.choice (someDiagram (g+3))
  let B : Base:=⟨g+3,by omega,M⟩
  let T : ExposureTables B := ⟨Classical.choice ((childrenSpec B).existsScan),
    Classical.choice ((exposureSpec B).existsScan),Classical.choice ((generatorSpec B).existsScan)⟩
  let K:=Classical.choice ((boundSpec B).existsScan)
  let E:=Classical.choice ((extSpec B).existsScan)
  let C:=combinedGradeNumeric T K E g (Nat.le_refl _)
  obtain ⟨R⟩:=(PrefixSum.parameter (uParameter T K E) (wideGradeParameter g (Nat.le_refl _))).evaluator.existsBank
  obtain ⟨H,hH⟩:=Parameter.Bank.globalExists R
  have h:=grammar C R hH
  rw [combinedGradeCodes] at h
  exact h
theorem combinedGradeWF (g : Nat) : WellFounded (before (Codes.combinedGrade g)) := by
  let h:=combinedGradeStock g (g+3) (Nat.le_refl _)
  let i : Aperture.Tier.Source.Target.Input (g+3) :=
    ⟨Codes.gradeComparator g,Classical.choose h,Classical.choose_spec h⟩
  exact Aperture.Tier.Source.Target.wellFounded i
end Host

#print axioms Host.combinedGradeGrammar
#print axioms Host.combinedGradeWF
#print axioms gradeObjectWF
#print axioms combinedGradeStock
#print axioms combinedGradeNoBad
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation

