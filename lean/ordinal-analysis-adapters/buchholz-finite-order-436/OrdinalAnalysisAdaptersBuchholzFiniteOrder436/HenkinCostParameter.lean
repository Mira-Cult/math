import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostParamPaths
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinSetRecursion
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinWordOrder
open FiniteOrderAnalysis.HenkinDecoratedWords FiniteOrderAnalysis.HenkinCollapseWellFounded
open FiniteOrderAnalysis.HenkinRelativeWordOrder
open ClassicalBuchholz.DecoratedWordNumeric
open ClassicalBuchholz.FullObject.Compare (strongInduction)
open FiniteTrace.LazyNumeric
open Aperture.PRA (Z O)
noncomputable section
variable {B : Base}


variable {top : Bool} {r : Q B→Q B→Prop}
variable (C : Lex top r)

theorem transWeak (tr : ∀ a b c,r a b → r b c → r a c) : ∀ a b c,C.lt a b → C.lt b c → C.lt a c := by
  apply strongInduction (P:=fun a=>∀ b c,C.lt a b → C.lt b c → C.lt a c)
  · apply allQ;apply allQ
    let a:=(Term.here B base).old (s:=.nat) |>.old (s:=.nat)
    let b:=(Term.here B (ext .nat base)).old (s:=.nat)
    let c:=Term.here B (ext .nat (ext .nat base))
    let h:=((root.next .nat).next .nat).next .nat
    exact Form.arr (C.visible h a b) (Form.arr (C.visible h b c) (C.visible h a c))
  · intro a ih b c h g
    rcases word a with rfl|⟨i,t,rfl⟩
    · have e:=(C.zeroLeft b).mp h
      apply (C.zeroLeft c).mpr
      exact ⟨e.1,fun z=>Bool.noConfusion (e.1.symm.trans ((C.zeroRight b).mp (z ▸ g)).1)⟩
    · rcases word b with rfl|⟨j,u,rfl⟩
      · exact Bool.noConfusion (((C.zeroRight _).mp h).1.symm.trans ((C.zeroLeft _).mp g).1)
      · rcases word c with rfl|⟨k,v,rfl⟩
        · exact (C.zeroRight _).mpr ⟨((C.zeroRight _).mp g).1,push_ne _ _⟩
        · apply (C.cons _ _ _ _).mpr
          rcases (C.cons _ _ _ _).mp h with h|⟨e,h⟩ <;> rcases (C.cons _ _ _ _).mp g with g|⟨f,g⟩
          · exact .inl (tr _ _ _ h g)
          · exact .inl (f ▸ h)
          · exact .inl (e.symm ▸ g)
          · exact .inr ⟨e.trans f,ih t (tail_lt _ _) _ _ h g⟩

theorem irreflWeak (irr : ∀ a,¬r a a) : ∀ a,¬ C.lt a a := by
  apply strongInduction (P:=fun a=>¬ C.lt a a)
  · exact (C.visible (root.next .nat) (Term.here B base) (Term.here B base)).neg
  · intro a ih h
    rcases word a with rfl|⟨i,t,rfl⟩
    · exact ((C.zeroLeft _).mp h).2 rfl
    · rcases (C.cons _ _ _ _).mp h with h|⟨_,h⟩
      · exact irr _ h
      · exact ih t (tail_lt _ _) h


def pathBefore (H : Nat) := ParamLex.lt (markBefore (B:=B)) true H

theorem pathBeforeSeen : RealVisible B pathBefore := ParamLex.visible markBefore true markBeforeSeen

theorem pathBeforeCongr (M : Membership B) {H H' : Nat} {P : Q B→Prop} (pv : UnaryVisible B P)
    (eq : ∀ a b,P a→P b→(BaseRel (B:=B) H a b↔BaseRel H' a b))
    {a b : Q B} (ha : Supports (pathSupport M) P a) (hb : Supports (pathSupport M) P b) :
    pathBefore H a b↔pathBefore H' a b :=
  ParamLex.agrees markBefore true markBeforeSeen M (markAlphabetVisible M pv)
    (fun _ _ h g=>markBeforeCongr M pv eq h g) ((pathSupportIff M a).mp ha) ((pathSupportIff M b).mp hb)

theorem pathTrans {H : Nat} (lin : RelativeCompare.LinearBase (BaseRel (B:=B) H)) :
    ∀ a b c : Q B,pathBefore H a b→pathBefore H b c→pathBefore H a c := by
  obtain ⟨L,hl⟩:=ParamLex.existsSpec markBefore true markBeforeSeen H
  let D:=ParamLex.ofSpec markBefore true hl
  have eq (a b : Q B) : pathBefore H a b↔D.lt a b := ParamLex.exactCmp markBefore true hl a b
  intro a b c h g
  exact (eq a c).mpr (transWeak D (markBeforeTrans lin) _ _ _ ((eq a b).mp h) ((eq b c).mp g))

theorem pathIrrefl {H : Nat} (lin : RelativeCompare.LinearBase (BaseRel (B:=B) H)) :
    ∀ a : Q B,¬pathBefore H a a := by
  obtain ⟨L,hl⟩:=ParamLex.existsSpec markBefore true markBeforeSeen H
  let D:=ParamLex.ofSpec markBefore true hl
  intro a h
  exact irreflWeak D (markBeforeIrrefl lin) a ((ParamLex.exactCmp markBefore true hl a a).mp h)

theorem pathTotal (M : Membership B) {H : Nat} (lin : RelativeCompare.LinearBase (BaseRel (B:=B) H))
    (c a b : Q B) (ha : legalFrom M c a) (hb : legalFrom M c b) :
    pathBefore H a b∨a=b∨pathBefore H b a := by
  obtain ⟨L,hl⟩:=ParamLex.existsSpec markBefore true markBeforeSeen H
  let D:=ParamLex.ofSpec markBefore true hl
  have eq (a b : Q B) : pathBefore H a b↔D.lt a b := ParamLex.exactCmp markBefore true hl a b
  rcases costLexTotal M lin D a b c ha hb with h|e|h
  · exact .inl ((eq a b).mpr h)
  · exact .inr (.inl e)
  · exact .inr (.inr ((eq b a).mpr h))

theorem pathPreserve (M : Membership B) {H : Nat} (_lin : RelativeCompare.LinearBase (BaseRel (B:=B) H))
    (c : Q B) (hc : CostGood c) {P : Q B→Prop} (pv : UnaryVisible B P)
    (wf : NoBad B (Restrict P (BaseRel H))) :
    NoBad B (Restrict (fun w=>legalFrom M (Aperture.PRA.S c) w∧Supports (pathSupport M) P w) (pathBefore (B:=B) H)) := by
  obtain ⟨L⟩:=lexExists false (fun h a b=>baseSeen h (h .real H) a b)
  obtain ⟨D,j⟩:=ParamLex.existsSpec markBefore true markBeforeSeen H
  let C:=ParamLex.ofSpec markBefore true j
  have eq : ∀ a b : Q B,markBefore H a b↔MarkBefore L a b:=markBeforeExact L
  have hw : NoBad B (Restrict (markAlphabet M P) (markBefore (B:=B) H)) :=
    NoBad.mono (markAlphabetWF M L pv wf) (fun a b h=>⟨h.1,h.2.1,(eq a b).mp h.2.2⟩)
  apply NoBad.mono (decoratedTrieWF M (markAlphabetVisible M pv) C hw c hc)
  intro a b h
  exact ⟨⟨(pathSupportIff M a).mp h.1.2,h.1.1.2⟩,
    ⟨(pathSupportIff M b).mp h.2.1.2,h.2.1.1.2⟩,
    (ParamLex.exactCmp markBefore true j a b).mp h.2.2⟩

/-- A finite-cost component with its actual receipt-checked carrier.
All arguments use finite supports, and actual model-relative
preservation follows from the checked cost root. -/
def costParameter (M : Membership B) (c : Q B) (hc : CostGood c) : Parameter B where
  support:=pathSupport M
  supportVisible:=pathSupportVisible M
  valid:=fun _=>legalFrom M (Aperture.PRA.S c)
  before:=pathBefore
  validVisible:=fun h _ t=>legalFromSeen M h (Term.fixed h (Aperture.PRA.S c)) t
  beforeVisible:=pathBeforeSeen
  validCongr:=fun _ _ {_} _ _ _ _=>Iff.rfl
  beforeCongr:=fun _ _ {_} pv eq _ _ ha hb=>pathBeforeCongr M pv eq ha hb
  trans:=fun _ lin _ _ _ _ _ _=>pathTrans lin _ _ _
  irrefl:=fun _ lin _ _=>pathIrrefl lin _
  total:=fun _ lin a b ha hb=>pathTotal M lin _ a b ha hb
  preserve:=fun _ lin _ pv wf=>pathPreserve M lin c hc pv wf

#print axioms costParameter
end
end FiniteOrderAnalysis.HenkinCostAccessibility
