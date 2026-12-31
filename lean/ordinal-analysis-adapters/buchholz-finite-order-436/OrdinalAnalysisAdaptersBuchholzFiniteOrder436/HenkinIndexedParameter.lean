import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinClockParameter
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinClockCombined
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders HenkinCollapseWellFounded
open FiniteOrderAnalysis.HenkinNumericRecursion HenkinOrderProduct
noncomputable section
variable {B : Base}

/-- A source-visible, internally natural-indexed family of parameters. -/
structure VisibleParameterFamily (B : Base) where
  fiber : Q B→Parameter B
  supportSeen : ∀ {Y : Type} {e : Y→Assign.Map} {d p t : Y→Q B},
    Rich e→Term e d→Term e p→Term e t→Form B.table e (fun y=>(fiber (d y)).support (p y) (t y))
  validSeen : ∀ {Y : Type} {e : Y→Assign.Map} {d t : Y→Q B} {H : Y→Nat},
    Rich e→Atom e .real H→Term e d→Term e t→Form B.table e (fun y=>(fiber (d y)).valid (H y) (t y))
  beforeSeen : ∀ {Y : Type} {e : Y→Assign.Map} {d a b : Y→Q B} {H : Y→Nat},
    Rich e→Atom e .real H→Term e d→Term e a→Term e b→Form B.table e (fun y=>(fiber (d y)).before (H y) (a y) (b y))

namespace VisibleParameterFamily
variable (F : VisibleParameterFamily B)
def support (a t : Q B) := (F.fiber (left t)).support a (right t)
def valid (H : Nat) (t : Q B) := (F.fiber (left t)).valid H (right t)
def before (H : Nat) (a b : Q B) := left a<left b∨left a=left b∧(F.fiber (left a)).before H (right a) (right b)

theorem validCongr {H H' : Nat} {P : Q B→Prop}
    (pv : UnaryVisible B P) (eq : ∀ a b,P a→P b→(BaseRel H a b↔BaseRel H' a b)) (t : Q B)
    (hs : Supports F.support P t) : F.valid H t↔F.valid H' t :=
  (F.fiber (left t)).validCongr H H' pv eq _ hs

theorem beforeCongr {H H' : Nat} {P : Q B→Prop}
    (pv : UnaryVisible B P) (eq : ∀ a b,P a→P b→(BaseRel H a b↔BaseRel H' a b)) (a b : Q B)
    (ha : Supports F.support P a) (hb : Supports F.support P b) : F.before H a b↔F.before H' a b := by
  unfold before
  refine or_congr Iff.rfl (and_congr_right (fun e=>?_))
  have hb' : Supports (F.fiber (left a)).support P (right b) := by rw [e];exact hb
  exact (F.fiber (left a)).beforeCongr H H' pv eq _ _ ha hb'

theorem trans {H : Nat} (lin : RelativeCompare.LinearBase (BaseRel (B:=B) H))
    {a b c : Q B} (ha : F.valid H a) (hb : F.valid H b) (hc : F.valid H c)
    (h : F.before H a b) (h' : F.before H b c) : F.before H a c := by
  rcases h with h|⟨e,h⟩ <;> rcases h' with h'|⟨f,h'⟩
  · exact .inl (Numerics.lt_trans h h')
  · exact .inl (f ▸ h)
  · exact .inl (e.symm ▸ h')
  · have hb' : (F.fiber (left a)).valid H (right b) := by rw [e];exact hb
    have hc' : (F.fiber (left a)).valid H (right c) := by rw [e,f];exact hc
    have hh : (F.fiber (left a)).before H (right b) (right c) := by rw [e];exact h'
    exact .inr ⟨e.trans f,(F.fiber (left a)).trans H lin _ _ _ ha hb' hc' h hh⟩

theorem irrefl {H : Nat} (lin : RelativeCompare.LinearBase (BaseRel (B:=B) H))
    {a : Q B} (ha : F.valid H a) : ¬F.before H a a := by
  rintro (h|⟨_,h⟩)
  · exact Numerics.not_lt (Numerics.le_refl _) h
  · exact (F.fiber (left a)).irrefl H lin _ ha h

theorem total {H : Nat} (lin : RelativeCompare.LinearBase (BaseRel (B:=B) H))
    {a b : Q B} (ha : F.valid H a) (hb : F.valid H b) : F.before H a b∨a=b∨F.before H b a := by
  rcases Numerics.trichotomy (left a) (left b) with h|e|h
  · exact .inl (.inl h)
  · have hb' : (F.fiber (left a)).valid H (right b) := by rw [e];exact hb
    rcases (F.fiber (left a)).total H lin _ _ ha hb' with h|h|h
    · exact .inl (.inr ⟨e,h⟩)
    · exact .inr (.inl (by rw [←joinEta a,←joinEta b,e,h]))
    · exact .inr (.inr (.inr ⟨e.symm,e ▸ h⟩))
  · exact .inr (.inr (.inl h))

theorem preserve {H : Nat} (lin : RelativeCompare.LinearBase (BaseRel (B:=B) H))
    {P : Q B→Prop} (pv : UnaryVisible B P) (wf : NoBad B (Restrict P (BaseRel (B:=B) H))) :
    NoBad B (Restrict (fun t=>F.valid H t∧Supports F.support P t) (F.before H)) := by
  let fiber (d : Q B) := Restrict (fun t=>(F.fiber d).valid H t∧Supports (F.fiber d).support P t) ((F.fiber d).before H)
  have hf : ∀ d,NoBad B (fiber d) := fun d=>(F.fiber d).preserve H lin P pv wf
  apply NoBad.mono (dependentLexMapNoBad leftVisible rightVisible (natNoBad B) hf)
  intro a b h
  rcases h.2.2 with h'|⟨e,h'⟩
  · exact .inl h'
  · exact .inr ⟨e,⟨e ▸ h.1,h.2.1,e ▸ h'⟩⟩

def parameter : Parameter B where
  support:=F.support
  supportVisible:=fun hr a t=>F.supportSeen hr (leftVisible hr t) a (rightVisible hr t)
  valid:=F.valid
  before:=F.before
  validVisible:=fun hr g t=>F.validSeen hr g (leftVisible hr t) (rightVisible hr t)
  beforeVisible:=fun hr g a b=>Form.disj (seenLt (leftVisible hr a) (leftVisible hr b))
    (Form.conj (same (leftVisible hr a) (leftVisible hr b))
      (F.beforeSeen hr g (leftVisible hr a) (rightVisible hr a) (rightVisible hr b)))
  validCongr:=fun _ _ {_} pv eq t hs=>F.validCongr pv eq t hs
  beforeCongr:=fun _ _ {_} pv eq a b ha hb=>F.beforeCongr pv eq a b ha hb
  trans:=fun _ lin _ _ _ ha hb hc h k=>F.trans lin ha hb hc h k
  irrefl:=fun _ lin _ ha=>F.irrefl lin ha
  total:=fun _ lin _ _ ha hb=>F.total lin ha hb
  preserve:=fun _ lin _ pv wf=>F.preserve lin pv wf

#print axioms preserve
end VisibleParameterFamily
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder

