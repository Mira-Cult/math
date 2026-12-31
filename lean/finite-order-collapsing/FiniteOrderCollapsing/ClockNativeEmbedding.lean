import FiniteOrderCollapsing.ClockNative
import OrdinalAnalysis.VerifiedNotation

/-! Exact well-order of the canonical physical-history marker image.
The unrestricted recursively supported collapse order is not asserted to
be this image: arbitrary supported terms require a separate upper proof. -/
set_option autoImplicit false
namespace FiniteTrace.ClockNative
open OrdinalAnalysis StagedBH

def fixedHistoryOrder (g d : Nat) : Order (List Nat) where
  legal w := accepted g d w = true
  before a b := Aperture.KB.before a b = true

def fixedHistoryNotation (g d : Nat) : OrdinalNotation :=
  OrdinalNotation.ofOrder (fixedHistoryOrder g d)

theorem fixedHistoryWF (g d : Nat) : WellFoundedSpec (fixedHistoryOrder g d) := by
  let t := Aperture.Graded.cap g d true
  let name : (fixedHistoryOrder g d).Carrier → Nat := fun w => Aperture.KB.pack w.val
  constructor
  apply Subrelation.wf (r := InvImage (fun x y => Aperture.KB.earlier t x y = true) name)
  · intro a b h
    have ha : Aperture.KB.valid t a.val = true := by
      rw [← accepted_exact g d a.val]
      exact a.property
    have hb : Aperture.KB.valid t b.val = true := by
      rw [← accepted_exact g d b.val]
      exact b.property
    change Aperture.KB.before a.val b.val = true at h
    simpa [InvImage,name,Aperture.KB.earlier,Aperture.KB.unpack_pack,ha,hb] using h
  · exact InvImage.wf name (Aperture.KB.wf t)

instance fixedHistoryWellOrdered (g d : Nat) : WellOrderedNotation (fixedHistoryNotation g d) where
  irrefl a _ := by
    intro h
    have eq : Aperture.KB.before (show List Nat from a) (show List Nat from a) = false := Aperture.KB.irr _
    exact Bool.noConfusion (eq.symm.trans h)
  trans _ _ _ _ _ _ h k := Aperture.KB.chain h k
  total a b _ _ := Aperture.KB.linear a b
  wf := fixedHistoryWF g d

def fixedMarkerOrder (g d : Nat) : Order (Term Trace) where
  legal a := ∃ w, accepted g d w = true ∧ mark g d w = a
  before a b := compare spec a b = .lt

def fixedMarkerNotation (g d : Nat) : OrdinalNotation :=
  OrdinalNotation.ofOrder (fixedMarkerOrder g d)

def readMarker : Term Trace → List Nat
  | .psi _ (.history _ _ w) _ => w.map List.length
  | _ => []

@[simp] theorem readMarker_mark (g d : Nat) (w : List Nat) :
    readMarker (mark g d w) = w := by
  simp [readMarker,mark,lists,List.map_map,Function.comp_def]

def fixedMarkerMap (g d : Nat) (a : (fixedHistoryOrder g d).Carrier) :
    (fixedMarkerOrder g d).Carrier :=
  ⟨mark g d a.val,⟨a.val,a.property,rfl⟩⟩

def fixedMarkerInverse (g d : Nat) (a : (fixedMarkerOrder g d).Carrier) :
    (fixedHistoryOrder g d).Carrier := by
  refine ⟨readMarker a.val,?_⟩
  obtain ⟨w,hw,h⟩ := a.property
  rw [← h,readMarker_mark]
  exact hw

def fixedMarkerIso (g d : Nat) :
    Capability.Notation.OrderIsomorphism (fixedHistoryOrder g d) (fixedMarkerOrder g d) where
  forward := {
    embed := fixedMarkerMap g d
    injective := by
      intro a b h
      apply Subtype.ext
      have h' := congrArg (fun t => readMarker (Subtype.val t)) h
      simpa [fixedMarkerMap] using h'
    exact := fun a b => mark_order_exact g d a.val b.val }
  inverse := fixedMarkerInverse g d
  leftInverse a := by
    apply Subtype.ext
    exact readMarker_mark g d a.val
  rightInverse a := by
    apply Subtype.ext
    obtain ⟨w,_,h⟩ := a.property
    change mark g d (readMarker a.val) = a.val
    rw [←h,readMarker_mark]

theorem fixedMarkerWF (g d : Nat) : WellFoundedSpec (fixedMarkerOrder g d) := by
  constructor
  exact Subrelation.wf (fun {_a _b} h => ((fixedMarkerIso g d).inverseExact _ _).mpr h)
    (InvImage.wf (fixedMarkerIso g d).inverse (fixedHistoryWF g d).wf)

instance fixedMarkerWellOrdered (g d : Nat) : WellOrderedNotation (fixedMarkerNotation g d) where
  irrefl := Capability.Notation.irrefl_ofWellFounded (fixedMarkerWF g d)
  trans a b c ha hb hc hab hbc := by
    let I := fixedMarkerIso g d
    let x : (fixedMarkerOrder g d).Carrier := ⟨a,ha⟩
    let y : (fixedMarkerOrder g d).Carrier := ⟨b,hb⟩
    let z : (fixedMarkerOrder g d).Carrier := ⟨c,hc⟩
    have h₁ := (I.inverseExact x y).mpr hab
    have h₂ := (I.inverseExact y z).mpr hbc
    have h₃ : (fixedHistoryOrder g d).lt (I.inverse x) (I.inverse z) :=
      Aperture.KB.chain h₁ h₂
    exact (I.inverseExact x z).mp h₃
  total a b ha hb := by
    let I := fixedMarkerIso g d
    let x : (fixedMarkerOrder g d).Carrier := ⟨a,ha⟩
    let y : (fixedMarkerOrder g d).Carrier := ⟨b,hb⟩
    rcases Aperture.KB.linear (I.inverse x).val (I.inverse y).val with eq|h|h
    · left
      have same : I.inverse x = I.inverse y := Subtype.ext eq
      have e := congrArg I.forward.embed same
      rw [I.rightInverse x,I.rightInverse y] at e
      exact congrArg Subtype.val e
    · exact Or.inr (Or.inl ((I.inverseExact x y).mp h))
    · exact Or.inr (Or.inr ((I.inverseExact y x).mp h))
  wf := fixedMarkerWF g d

theorem fixedMarkerLegal (g d : Nat) (a : (fixedMarkerOrder g d).Carrier) :
    legal spec (g+d) a.val = true := by
  obtain ⟨w,hw,h⟩ := a.property
  rw [←h]
  exact mark_legal _ _ _ _ (Nat.le_refl _) hw

theorem fixedMarkerBelowEndpoint (g d : Nat) (a : (fixedMarkerOrder g d).Carrier) :
    compare spec a.val (endpoint g d) = .lt := by
  obtain ⟨w,_,h⟩ := a.property
  rw [←h]
  exact mark_below_endpoint g d w

#print axioms fixedHistoryWF
#print axioms fixedMarkerIso
#print axioms fixedMarkerWF
#print axioms fixedMarkerWellOrdered
#print axioms fixedMarkerLegal
end FiniteTrace.ClockNative
