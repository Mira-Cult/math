import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCombinedStock
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinStandardNumerals
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinStandardNumerals FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinCollapseWellFounded FiniteOrderAnalysis.HenkinCollapseInsertion
open FiniteOrderAnalysis.HenkinCollapseNumericRules
open Aperture.PRA (at2 at3)
noncomputable section
variable {B : Base} {L : Parameter B}

namespace Host
/-- The final padded comparator as an incoming base comparator with a dummy parameter. -/
def liftBase (p : PR 2) : PR 3 := Aperture.Code.two p (.proj 1) (.proj 2)
def validCode (K : Codes) := K.valid (liftBase (finalPR K.rule))
def argCode (K : Codes) := K.before (liftBase (finalPR K.rule))
def support (K : Codes) (a t : Nat) := test K.support a t=1
def valid (K : Codes) (t : Nat) := test (validCode K) 0 t=1
def arg (K : Codes) (a b : Nat) := (argCode K).eval (cons 0 (cons a (cons b Fin.elim0)))=1
def admitted (K : Codes) (t : Nat) := Aperture.Code.unary (admissionPR K.rule) t=1
def before (K : Codes) (a b : Nat) := test (finalPR K.rule) a b=1

/-- A complete standard-Nat structural presentation of the actual
numerically encoded BH syntax, not an existentially chosen order. -/
structure Grammar (K : Codes) : Prop where
  supportBound : ∀ a t,support K a t→a<t
  formation : ∀ t,admitted K t↔valid K t∧∀ a,support K a t→admitted K a
  comparison : ∀ a b,admitted K a→admitted K b→
    (before K a b↔(arg K a b∧∀ s,support K s a→before K s b)∨
      ∃ s,support K s b∧(a=s∨before K a s))
  trans : ∀ a b c,before K a b→before K b c→before K a c
  irrefl : ∀ a,¬before K a a
  total : ∀ a b,before K a b∨a=b∨before K b a
  invalidFirst : ∀ a b,¬admitted K a→admitted K b→before K a b
  invalidNumeric : ∀ a b,¬admitted K a→¬admitted K b→(before K a b↔a<b)

theorem liftExact (p : PR 2) (q a b : Q B) : at3 (liftBase p) q a b=at2 p a b := by
  unfold liftBase Aperture.PRA.at3
  rw [Aperture.PRA.twoE,Aperture.PRA.Equations.proj,Aperture.PRA.Equations.proj]
  rfl

variable (C : NumericInterpretation L) (R : RBank L) {H : Nat}
variable (hg : Parameter.Bank.globalSpec R H)

include R hg in
theorem baseLaw (a b : Q B) :
    BaseRel H a b↔at2 (finalPR C.codeRule) a b=Aperture.PRA.O :=
  (hg a b).trans (finalExact C R a b).symm

theorem supportStd (a t : Nat) :
    L.support (Numerics.numeral B a) (Numerics.numeral B t)↔support (codes C) a t :=
  (C.supportExact _ _).trans (at2One C.supportCode a t)

include R hg in
theorem validStd (t : Nat) : L.valid H (Numerics.numeral B t)↔valid (codes C) t := by
  have h := C.validExact (liftBase (finalPR C.codeRule)) H (Numerics.numeral B 0) (Parameter.Bank.globalLinear R hg)
    (fun a b=>by rw [liftExact];exact baseLaw C R hg a b) (Numerics.numeral B t)
  exact h.trans (at2One (validCode (codes C)) 0 t)

include R hg in
theorem argStd (a b : Nat) : L.before H (Numerics.numeral B a) (Numerics.numeral B b)↔arg (codes C) a b := by
  have h := C.beforeExact (liftBase (finalPR C.codeRule)) H (Numerics.numeral B 0) (Parameter.Bank.globalLinear R hg)
    (fun a b=>by rw [liftExact];exact baseLaw C R hg a b) (Numerics.numeral B a) (Numerics.numeral B b)
  exact h.trans (at3One (argCode (codes C)) 0 a b)

theorem admittedStd (t : Nat) : admitted (codes C) t↔R.carrier (Numerics.numeral B t) :=
  (at1One (admissionPR C.codeRule) t).symm.trans (admissionExact C R _)

theorem beforeStd (a b : Nat) : before (codes C) a b↔
    HenkinVisiblePadding.padded R.carrier R.less (Numerics.numeral B a) (Numerics.numeral B b) :=
  (at2One (finalPR C.codeRule) a b).symm.trans (finalExact C R _ _)

include R hg in
theorem baseStd (a b : Nat) : before (codes C) a b↔BaseRel H (Numerics.numeral B a) (Numerics.numeral B b) :=
  (beforeStd C R a b).trans (hg _ _).symm

theorem supportBoundNat (a t : Nat) (h : support (codes C) a t) : a<t :=
  numeralLt.mp (C.supportBound _ _ ((supportStd C _ _).mpr h))

include R hg in
theorem formationNat (t : Nat) : admitted (codes C) t↔valid (codes C) t∧∀ a,support (codes C) a t→admitted (codes C) a := by
  rw [admittedStd C R,carrierGrammar C R hg,validStd C R hg]
  apply and_congr_right
  intro _
  constructor
  · intro h a ha
    exact (admittedStd C R a).mpr (h _ ((supportStd C _ _).mpr ha))
  · intro h x hx
    obtain ⟨a,_,rfl⟩:=boundedStandard (C.supportBound _ _ hx)
    exact (admittedStd C R a).mp (h _ ((supportStd C _ _).mp hx))

include R hg in
theorem comparisonNat (a b : Nat) (ha : admitted (codes C) a) (hb : admitted (codes C) b) :
    before (codes C) a b↔(arg (codes C) a b∧∀ s,support (codes C) s a→before (codes C) s b)∨
      ∃ s,support (codes C) s b∧(a=s∨before (codes C) a s) := by
  have ca:=(admittedStd C R a).mp ha
  have cb:=(admittedStd C R b).mp hb
  rw [beforeStd C R,HenkinVisiblePadding.agrees ca cb,rawComparison R hg ca cb,argStd C R hg]
  constructor
  · rintro (⟨h,g⟩|⟨s,hs,e|lt⟩)
    · exact .inl ⟨h,fun s hs=> (beforeStd C R s b).mpr
        ((HenkinVisiblePadding.agrees (R.fullSupportBelow ca ((supportStd C _ _).mpr hs)).1 cb).mpr
          (g _ ((supportStd C _ _).mpr hs)))⟩
    · obtain ⟨s',_,rfl⟩:=boundedStandard (C.supportBound _ _ hs)
      exact .inr ⟨s',(supportStd C _ _).mp hs,.inl (Numerics.num_eq.mp e)⟩
    · obtain ⟨s',_,rfl⟩:=boundedStandard (C.supportBound _ _ hs)
      exact .inr ⟨s',(supportStd C _ _).mp hs,.inr ((beforeStd C R _ _).mpr
        ((HenkinVisiblePadding.agrees ca (R.fullSupportBelow cb hs).1).mpr lt))⟩
  · rintro (⟨h,g⟩|⟨s,hs,e|lt⟩)
    · refine .inl ⟨h,?_⟩
      intro s hs
      obtain ⟨s',_,rfl⟩:=boundedStandard (C.supportBound _ _ hs)
      exact (HenkinVisiblePadding.agrees (R.fullSupportBelow ca hs).1 cb).mp
        ((beforeStd C R s' b).mp (g s' ((supportStd C _ _).mp hs)))
    · exact .inr ⟨_,(supportStd C _ _).mpr hs,.inl (congrArg (Numerics.numeral B) e)⟩
    · have h: L.support (Numerics.numeral B s) (Numerics.numeral B b):=(supportStd C _ _).mpr hs
      exact .inr ⟨_,h,.inr ((HenkinVisiblePadding.agrees ca (R.fullSupportBelow cb h).1).mp ((beforeStd C R a s).mp lt))⟩

include R hg in
include R hg in
theorem grammar : Grammar (codes C) where
  supportBound:=supportBoundNat C
  formation:=formationNat C R hg
  comparison:=comparisonNat C R hg
  trans:=fun a b c h g=>(baseStd C R hg _ _).mpr ((Parameter.Bank.globalLinear R hg).trans _ _ _
    ((baseStd C R hg _ _).mp h) ((baseStd C R hg _ _).mp g))
  irrefl:=fun a h=>(Parameter.Bank.globalLinear R hg).irrefl _ ((baseStd C R hg _ _).mp h)
  total:=by
    intro a b
    rcases (Parameter.Bank.globalLinear R hg).total (Numerics.numeral B a) (Numerics.numeral B b) with h|e|h
    · exact .inl ((baseStd C R hg _ _).mpr h)
    · exact .inr (.inl (Numerics.num_eq.mp e))
    · exact .inr (.inr ((baseStd C R hg _ _).mpr h))
  invalidFirst:=by
    intro a b ha hb
    exact (beforeStd C R _ _).mpr (.inr ⟨fun h=>ha ((admittedStd C R _).mpr h),.inl ((admittedStd C R _).mp hb)⟩)
  invalidNumeric:=by
    intro a b ha hb
    rw [beforeStd C R]
    have ca : ¬R.carrier (Numerics.numeral B a) := fun h=>ha ((admittedStd C R _).mpr h)
    have cb : ¬R.carrier (Numerics.numeral B b) := fun h=>hb ((admittedStd C R _).mpr h)
    simp [HenkinVisiblePadding.padded,ca,cb,numeralLt]

theorem combinedGrammar (g n : Nat) : Grammar (Codes.combined g n) := by
  let M:=Classical.choice (someDiagram (g+2))
  let B : Base:=⟨g+2,by omega,M⟩
  let T : ExposureTables B := ⟨Classical.choice ((childrenSpec B).existsScan),
    Classical.choice ((exposureSpec B).existsScan),Classical.choice ((generatorSpec B).existsScan)⟩
  let K:=Classical.choice ((boundSpec B).existsScan)
  let E:=Classical.choice ((extSpec B).existsScan)
  let C:=combinedNumeric T K E g n (Nat.le_refl _)
  obtain ⟨R⟩:=(PrefixSum.parameter (uParameter T K E) (Parameter.clockCut g n (Nat.le_refl _))).evaluator.existsBank
  obtain ⟨H,hH⟩:=Parameter.Bank.globalExists R
  have h:=grammar C R hH
  rw [combinedCodes] at h
  exact h

theorem combinedWF (g n : Nat) : WellFounded (before (Codes.combined g n)) := by
  let h:=combinedStock g n (g+2) (Nat.le_refl _)
  let i : Aperture.Tier.Source.Target.Input (g+2) :=
    ⟨Codes.comparator g n,Classical.choose h,Classical.choose_spec h⟩
  exact Aperture.Tier.Source.Target.wellFounded i

/-- An explicitly binary admission bit; exact same predicate as the raw
row lookup, with the possible numerical outputs normalized to {0,1}. -/
def admissionBit (K : Codes) : PR 1 := Aperture.Code.eqIf (admissionPR K.rule)
    (Aperture.Code.inc .zero) (Aperture.Code.inc .zero) .zero
theorem admissionBitExact (K : Codes) (t : Nat) :
    Aperture.Code.unary (admissionBit K) t=if admitted K t then 1 else 0 := by
  unfold admissionBit admitted Aperture.Code.unary
  simp only [Aperture.Code.runEq,Aperture.Code.runInc,PR.eval]
  split <;> simp_all

#print axioms combinedGrammar
#print axioms combinedWF
#print axioms admissionBitExact
end Host
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation

