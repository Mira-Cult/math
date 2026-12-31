import OrdinalAnalysis
import VeblenOrdinals.Syntax

/-! Classical Γ₀ notation profile, independent of operational clocks.
This is the fully checked *notation* of its classical ordinal benchmark,
not a new object proof of the ATR₀ calibration theorem. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersVeblen436
open OrdinalAnalysis Ordinal
open scoped Ordinal
open VeblenNotation

def gammaNotation : OrdinalNotation where
  Code := Raw
  order := {legal := Raw.Normal, before := fun a b => a.value < b.value}

instance gammaWellOrdered : WellOrderedNotation gammaNotation where
  irrefl a _ := lt_irrefl _
  trans a b c _ _ _ := lt_trans
  total a b ha hb := by
    rcases lt_trichotomy a.value b.value with h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Raw.value_injective a b ha hb h)
    · exact Or.inr (Or.inr h)
  wf := ⟨InvImage.wf (fun x : OrdinalExpr gammaNotation => x.val.value) wellFounded_lt⟩

def gammaDecision : DecisionOps gammaNotation.order where
  legalCheck := Raw.normalCheck
  lessCheck a b := a.compare b == .lt
  legalExact := Raw.normalCheck_exact
  lessExact a b ha hb := by
    change (a.compare b == Ordering.lt) = true ↔ a.value < b.value
    rw [beq_iff_eq,Raw.compare_exact _ _ (Raw.normal_ordered ha) (Raw.normal_ordered hb)]
    exact cmp_eq_lt_iff _ _

def gammaInterval : Order (Ordinal.{0}) where
  legal := fun a => a < Γ₀
  before := (· < ·)

/-- Exact isomorphism onto the full initial interval, not merely a
cofinal embedding. Actual finite syntax remains the source carrier. -/
noncomputable def gammaIso :
    Capability.Notation.OrderIsomorphism gammaNotation.order gammaInterval where
  forward :=
    { embed := fun a => ⟨a.val.value, Raw.value_lt_gamma a.val⟩
      injective := by
        intro a b h
        apply Subtype.ext
        exact Raw.value_injective a.val b.val a.property b.property (congrArg Subtype.val h)
      exact := by intro a b; rfl }
  inverse := fun a => ⟨Classical.choose (Raw.complete a.val a.property),
    (Classical.choose_spec (Raw.complete a.val a.property)).1⟩
  leftInverse a := by
    apply Subtype.ext
    exact Raw.value_injective _ _ (Classical.choose_spec (Raw.complete a.val.value (Raw.value_lt_gamma a.val))).1
      a.property (Classical.choose_spec (Raw.complete a.val.value (Raw.value_lt_gamma a.val))).2
  rightInverse a := by
    apply Subtype.ext
    exact (Classical.choose_spec (Raw.complete a.val a.property)).2

def atr0Key : Adapters.AdapterKey := ⟨"ATR₀", "classical Veblen Γ₀ notation", none⟩
def atr0Profile : Adapters.Profile atr0Key OrdinalNotation := ⟨gammaNotation⟩

instance atr0ProvidesWO : Adapters.Provides atr0Profile WellOrderedNotation :=
  Adapters.provide atr0Profile WellOrderedNotation gammaWellOrdered

instance atr0ProvidesDecision : Adapters.Provides atr0Profile (fun N => DecisionOps N.order) :=
  Adapters.provide atr0Profile (fun N => DecisionOps N.order) gammaDecision

def gammaAdd : OrdinalAssignment (OrdinalExpr gammaNotation × OrdinalExpr gammaNotation) gammaNotation :=
  fun p => ⟨p.1.val.plus p.2.val, (Raw.plus_exact p.1.val p.2.val p.1.property p.2.property).1⟩

theorem gammaAdd_value (a b : OrdinalExpr gammaNotation) :
    (gammaAdd (a,b)).val.value = a.val.value + b.val.value :=
  (Raw.plus_exact a.val b.val a.property b.property).2

def gammaVeblen : OrdinalAssignment (OrdinalExpr gammaNotation × OrdinalExpr gammaNotation) gammaNotation :=
  fun p => ⟨p.1.val.applyVeblen p.2.val,(Raw.applyVeblen_exact p.1.property p.2.property).1⟩

theorem gammaVeblen_value (a b : OrdinalExpr gammaNotation) :
    (gammaVeblen (a,b)).val.value = veblen a.val.value b.val.value :=
  (Raw.applyVeblen_exact a.property b.property).2

def gammaAddOperation : Capability.Notation.NotationOperation
    gammaNotation.order (fun a => a.val.value)
    (fun p : OrdinalExpr gammaNotation × OrdinalExpr gammaNotation => p.1.val.value + p.2.val.value)
    (fun _ => True) where
  compute p := some (gammaAdd p)
  exactDomain _ := by simp
  exactValue p a h := by
    have eq := Option.some.inj h
    subst a
    exact gammaAdd_value p.1 p.2

def gammaVeblenOperation : Capability.Notation.NotationOperation
    gammaNotation.order (fun a => a.val.value)
    (fun p : OrdinalExpr gammaNotation × OrdinalExpr gammaNotation => veblen p.1.val.value p.2.val.value)
    (fun _ => True) where
  compute p := some (gammaVeblen p)
  exactDomain _ := by simp
  exactValue p a h := by
    have eq := Option.some.inj h
    subst a
    exact gammaVeblen_value p.1 p.2

#print axioms gammaAddOperation
#print axioms gammaVeblenOperation
#print axioms gammaWellOrdered
#print axioms gammaDecision
#print axioms gammaIso
#print axioms gammaAdd_value
#print axioms gammaVeblen_value
end OrdinalAnalysisAdaptersVeblen436
