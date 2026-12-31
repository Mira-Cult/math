import AggregateFullCalibration
set_option autoImplicit false
set_option maxHeartbeats 250000
namespace NativeLongAsk.OrderSemantic.AggregateCalibration
open NativeLongAsk OrderFormation OrdinalAnalysis
open NativeLongAsk.HistoricalQuietGraph
open Aperture Aperture.Bridge Aperture.Code Aperture.Batch Aperture.Levels
open Z3Source Aperture.Formula
open FiniteOrderAnalysis.TaggedPresentations
open FiniteOrderAnalysis.HenkinOrderClosure
noncomputable section

def tagGuard (g tag : Nat) : PR 1 :=
  if tag%2=0 then stageGuard g (tag/2) else eqIf (.proj 0) .zero (constant 1) .zero

theorem tagGuardEven (g b : Nat) : tagGuard g (2*b)=stageGuard g b := by
  unfold tagGuard
  have h : (2*b)%2=0 := by omega
  have hd : (2*b)/2=b := by omega
  rw [ite_eq_left h,hd]

theorem tagGuardOdd (g b r : Nat) : unary (tagGuard g (2*b+1)) r=1 ↔ r=0 := by
  unfold tagGuard
  have h : (2*b+1)%2≠0 := by omega
  rw [ite_eq_right h]
  unfold unary
  rw [runEq,runConstant]
  change (if r=0 then 1 else 0)=1 ↔ _
  by_cases e:r=0 <;> simp [e]

/-- Exact finite dispatch on the stage/separator tag. The input is the
literal numerical pair (tag, local receipt or separator zero). -/
def guardDispatch (f : Nat → PR 1) : List Nat → PR 1
  | [] => .zero
  | i::is => eqIf (one first (.proj 0)) (constant i)
      (one (f i) (one second (.proj 0))) (guardDispatch f is)

theorem guardDispatchEval (f : Nat → PR 1) (is : List Nat) (i r : Nat) :
    unary (guardDispatch f is) (encode i r)=if i∈is then unary (f i) r else 0 := by
  induction is with
  | nil => rfl
  | cons j js ih =>
    unfold guardDispatch unary
    simp only [runEq,runConstant,runOne,runFirst,runSecond,PR.eval,cons,Fin.cases_zero,decoded]
    change (if i=j then unary (f j) r else unary (guardDispatch f js) (encode i r))=_
    rw [ih]
    by_cases h : i=j
    · simp [h,unary]
    · simp [h,unary]

def prefixGuardRaw (g n : Nat) : PR 1 := guardDispatch (tagGuard g) (List.range (2*n+2))

theorem prefixGuardRawEval (g n i r : Nat) :
    unary (prefixGuardRaw g n) (encode i r)=if i<2*n+2 then unary (tagGuard g i) r else 0 := by
  unfold prefixGuardRaw
  simp only [guardDispatchEval,List.mem_range]

/-- The valid numeric codes of the exact finite-prefix guard are precisely
the image of the genuine cutoff carrier, with no extra padding positions. -/
theorem prefixGuardRawRange (g n r : Nat) :
    unary (prefixGuardRaw g n) r=1 ↔ ∃ a : PrefixCarrier g n, fullCode g a.val=r := by
  constructor
  · intro hr
    let i := (decode r).1
    let q := (decode r).2
    have er : encode i q=r := encoded r
    rw [←er,prefixGuardRawEval] at hr
    by_cases bound : i<2*n+2
    · rw [ite_eq_left bound] at hr
      let b := i/2
      have bn : b≤n := by omega
      by_cases ev : i%2=0
      · have ie : i=2*b := by omega
        rw [ie,tagGuardEven] at hr
        obtain ⟨x,hx⟩ := (stageGuardRange g b q).mp hr
        let a : (fullOrder g).Carrier := ⟨⟨b⟩,⟨⟨false⟩,x⟩⟩
        refine ⟨⟨a,bn⟩,?_⟩
        change encode (2*b) (stageE g b x)=r
        rw [hx,←ie,er]
      · have ie : i=2*b+1 := by omega
        rw [ie,tagGuardOdd] at hr
        let a : (fullOrder g).Carrier := ⟨⟨b⟩,⟨⟨true⟩,⟨()⟩⟩⟩
        refine ⟨⟨a,bn⟩,?_⟩
        change encode (2*b+1) 0=r
        rw [←hr,←ie,er]
    · rw [ite_eq_right bound] at hr
      contradiction
  · rintro ⟨⟨a,ha⟩,rfl⟩
    rcases a with ⟨⟨b⟩,⟨⟨c⟩,x⟩⟩
    change b≤n at ha
    cases c
    · change unary (prefixGuardRaw g n) (encode (2*b) (stageE g b x))=1
      rw [prefixGuardRawEval,ite_eq_left (by omega : 2*b<2*n+2),tagGuardEven]
      exact (stageGuardRange g b _).mpr ⟨x,rfl⟩
    · change unary (prefixGuardRaw g n) (encode (2*b+1) 0)=1
      rw [prefixGuardRawEval,ite_eq_left (by omega : 2*b+1<2*n+2),tagGuardOdd]

def prefixGuard (g n : Nat) : PR 1 :=
  eqIf (prefixGuardRaw g n) (constant 1) (constant 1) .zero

theorem prefixGuardNormalized (g n r : Nat) :
    unary (prefixGuard g n) r=if unary (prefixGuardRaw g n) r=1 then 1 else 0 := by
  unfold prefixGuard unary
  rw [runEq,runConstant]
  rfl

theorem prefixGuardBit (g n r : Nat) :
    unary (prefixGuard g n) r=0 ∨ unary (prefixGuard g n) r=1 := by
  rw [prefixGuardNormalized]
  split <;> simp

theorem prefixGuardRange (g n r : Nat) :
    unary (prefixGuard g n) r=1 ↔ ∃ a : PrefixCarrier g n,fullCode g a.val=r := by
  rw [prefixGuardNormalized]
  have e := prefixGuardRawRange g n r
  by_cases h:unary (prefixGuardRaw g n) r=1 <;> simp [h,←e]

theorem rejectedRange (g n r : Nat) : unary (prefixGuard g n) (encode (2*n+2) r)=0 := by
  unfold prefixGuard unary
  rw [runEq,runConstant]
  change (if unary (prefixGuardRaw g n) (encode (2*n+2) r)=1 then 1 else 0)=0
  rw [prefixGuardRawEval]
  simp

def prefixCutPR (g n : Nat) : PR 2 := paddedCut (prefixPresent g n).code (prefixGuard g n)

theorem prefixCutStock (g n : Nat) : ∃ p : Pf, infer (Ctx.empty (g+2)) p=
    some ⟨[],[WO (formula (prefixCutPR g n))]⟩ := by
  unfold prefixCutPR
  exact cutStock (by omega) _ _ ⟨(prefixPresent g n).proof,(prefixPresent g n).checked⟩

theorem exactCutCmp (g n : Nat) (a b : PrefixCarrier g n) :
    test (prefixCutPR g n) (fullCode g a.val) (fullCode g b.val)=1 ↔ PrefixLT g n a b := by
  have ha := (prefixGuardRange g n _).mpr ⟨a,rfl⟩
  have hb := (prefixGuardRange g n _).mpr ⟨b,rfl⟩
  rw [prefixCutPR,paddedCutExact,ha,hb]
  simp only [Nat.one_ne_zero,ite_false]
  exact (prefixEmbedding g n).map_rel_iff

/-- Exact valid subtype of the fixed initial cutoff, and literal accepted
object-theory proof of the same all-N padded PR comparator. -/
theorem fixedCutOrderIso (g n : Nat) :
    ∃ e : PrefixCarrier g n→{r : Nat // unary (prefixGuard g n) r=1},
    (∀ a b,e a=e b→a=b) ∧ (∀ r,∃ a,e a=r) ∧
    (∀ a b,test (prefixCutPR g n) (e a).val (e b).val=1 ↔ PrefixLT g n a b) ∧
    ∃ p : Pf, infer (Ctx.empty (g+2)) p=some ⟨[],[WO (formula (prefixCutPR g n))]⟩ := by
  refine ⟨fun a=>⟨fullCode g a.val,(prefixGuardRange g n _).mpr ⟨a,rfl⟩⟩,?_,?_,?_,prefixCutStock g n⟩
  · intro a b h
    exact (prefixEmbedding g n).injective (congrArg Subtype.val h)
  · intro r
    obtain ⟨a,ha⟩ := (prefixGuardRange g n _).mp r.property
    exact ⟨a,Subtype.ext ha⟩
  · exact exactCutCmp g n

#print axioms prefixGuardRange
#print axioms prefixCutStock
#print axioms fixedCutOrderIso
end
end NativeLongAsk.OrderSemantic.AggregateCalibration
