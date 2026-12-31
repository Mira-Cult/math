import OrdinalAnalysisAdaptersBuchholzMathlib436.GoodsteinOrdinaryLower
set_option autoImplicit false
namespace OrdinalAnalysis.ClassicalAnchors
open Ordinal Set ClassicalBuchholz ClassicalPolynomial HereditaryGoodstein
open ParameterFreeReaders.Buchholz ParameterFreeReaders.Buchholz.Relative
noncomputable section
abbrev ALabel := A4Label (fun x y : Set.Iio oneType=>x.val<y.val)
abbrev AO := Set.Iio oneType
def C : A4Collapse oneType := oneCollapse.toA4
theorem oneTypeExact : oneType=bachmannHoward :=
  le_antisymm oneType_le (goodsteinLower oneCollapse)
def gVal (t : GOne) : Ordinal.{0} := value 1 (enc t.val)
theorem gValStrict {a b : GOne} (h : HereditaryGoodstein.Before cutLT a.val b.val) : gVal a<gVal b :=
  (semantic_lt_iff (semantic_of_legal (encLegal a.property) (encBounded a.val))
    (semantic_of_legal (encLegal b.property) (encBounded b.val))).mp (encBefore h)

def aVal (a : ALabel) : Ordinal.{0} :=
  gVal (liftGood ⟨A4Map (oneCollapse.theta ⟨.nil,.nil⟩) a,A4MapLegal _ a⟩)
theorem aValStrict {a b : ALabel} (h : a.before b) : aVal a<aVal b :=
  gValStrict (HereditaryGoodstein.Before.map oneEnum oneEnumStrict (A4MapBefore _ h))

theorem rawTotalOrd (a b : RawLabel AO) :
    a=b ∨ a.before (fun x y=>x.val<y.val) b ∨ b.before (fun x y=>x.val<y.val) a := by
  cases a <;> cases b <;> simp [RawLabel.before,RawLabel.tag]
  case unaryU.unaryU x y => exact Classical.em (x=y)
  case unaryV.unaryV x y => exact Classical.em (x=y)
  all_goals
    rename_i a b c d
    rcases lt_trichotomy a.val c.val with h|h|h
    · exact .inr (.inl (.inl h))
    · have e:a=c:=Subtype.ext h
      subst c
      rcases lt_trichotomy b.val d.val with h|h|h
      · exact .inr (.inl (.inr ⟨rfl,h⟩))
      · exact .inl ⟨rfl,Subtype.ext h⟩
      · exact .inr (.inr (.inr ⟨rfl,h⟩))
    · exact .inr (.inr (.inl h))

theorem aLabelTotal (a b : ALabel) : a=b ∨ a.before b ∨ b.before a := by
  cases a <;> cases b
  all_goals first
  | exact .inl rfl
  | exact .inr (.inl trivial)
  | exact .inr (.inr trivial)
  | rename_i p q
    rcases rawTotalOrd p q with e|e|e
    · exact .inl (congrArg A4Label.poly e)
    · exact .inr (.inl e)
    · exact .inr (.inr e)
  | rcases HereditaryGoodstein.Before.total (r:=fun x y : AO=>x.val<y.val) (fun x y=>by
      rcases lt_trichotomy x.val y.val with h|h|h
      · exact .inr (.inl h)
      · exact .inl (Subtype.ext h)
      · exact .inr (.inr h)) _ _ with h|h|h
    · exact .inl (congrArg A4Label.good (Subtype.ext h))
    · exact .inr (.inl h)
    · exact .inr (.inr h)

theorem aLabelTrans {a b c : ALabel} (h : a.before b) (h' : b.before c) : a.before c := by
  have hv: aVal a<aVal c:=(aValStrict h).trans (aValStrict h')
  rcases aLabelTotal a c with e|e|e
  · rw [e] at hv; exact (lt_irrefl _ hv).elim
  · exact e
  · exact (lt_asymm hv (aValStrict e)).elim

theorem aLabelWF : WellFounded (A4Label.before : ALabel→ALabel→Prop) :=
  Subrelation.wf (fun h=>aValStrict h) (InvImage.wf aVal Ordinal.lt_wf)
#print axioms aLabelWF
end
end OrdinalAnalysis.ClassicalAnchors

set_option autoImplicit false
