import FiniteOrderAnalysis.HenkinExponentOrder

/-! All local well-foundedness implications used in a constructor
normalization argument. A guarded parent order may use distinct
numerical receipt addresses: any source-visible map witnessing its
strict comparison into a constructor order suffices. -/
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinOrderConstructors
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinExponentOrder
noncomputable section
variable {B : Base}

theorem noBadPullback {f : Q B → Q B} (hv : VisibleMap B f) {r s : Q B → Q B → Prop}
    (wf : NoBad B s) (strict : ∀ y x, r y x → s (f y) (f x)) : NoBad B r := by
  rintro ⟨A,⟨x,hx⟩,steps⟩
  let P := mapImage B A (fun _ => True) f
  have visible : UnaryVisible B P := mapImageVisible A (trueVisible B) hv
  obtain ⟨C,hC⟩ := (unaryPredicate visible).comprehension B.enough
  have conv (z : Q B) : Mem B C z ↔ P z := by simpa only [Mem,lit_raw] using hC (raw z)
  apply wf
  refine ⟨C,⟨f x,(conv _).mpr ⟨x,hx,trivial,rfl⟩⟩,?_⟩
  intro z hz
  obtain ⟨w,hw,_,ew⟩ := (conv _).mp hz
  obtain ⟨y,hy,hyx⟩ := steps w hw
  exact ⟨f y,(conv _).mpr ⟨y,hy,trivial,rfl⟩,ew ▸ strict _ _ hyx⟩

def Padded (valid : Q B → Prop) (r : Q B → Q B → Prop) (y x : Q B) : Prop :=
  (¬ valid y ∧ (valid x ∨ (¬ valid x ∧ y<x))) ∨ (valid y ∧ valid x ∧ r y x)

/-- Invalid numerical addresses form an initial natural-order block.
All judgments are inside one (possibly nonstandard) source model. -/
theorem paddedNoBad {valid : Q B → Prop} (hv : UnaryVisible B valid) {r : Q B → Q B → Prop}
    (wf : NoBad B r) : NoBad B (Padded valid r) := by
  rintro ⟨A,ne,steps⟩
  by_cases bad : ∃ x, Mem B A x ∧ ¬ valid x
  · let P (x : Q B) := Mem B A x ∧ ¬ valid x
    have hP : UnaryVisible B P := fun h t=>Form.conj (memVisible A h t) (hv h t).neg
    obtain ⟨x,⟨hx,nv⟩,hmin⟩ := leastQ (unaryPredicate hP) bad
    obtain ⟨y,hy,hyx⟩ := steps x hx
    rcases hyx with ⟨ny,vx|⟨_,hlt⟩⟩|⟨_,vx,_⟩
    · exact nv vx
    · exact hmin _ hlt ⟨hy,ny⟩
    · exact nv vx
  · apply wf
    refine ⟨A,ne,?_⟩
    intro x hx
    obtain ⟨y,hy,hyx⟩ := steps x hx
    rcases hyx with ⟨ny,_⟩|⟨_,_,h⟩
    · exact (bad ⟨y,hy,ny⟩).elim
    · exact ⟨y,hy,h⟩

/-- Local constructor certificate. It records only ordered-position
formation, comparison maps, and genuine child relations. No
well-foundedness of any of the orders occurs in its fields. -/
inductive Constructor (B : Base) (family : Q B → Q B → Q B → Prop)
    (child : Q B → Q B → Prop) (n : Q B) : Prop where
  | leaf : (∀ y x, ¬ family n y x) → Constructor B family child n
  | sum (index address : Q B → Q B) (choose : Q B → Q B) :
      VisibleMap B index → VisibleMap B address → (∀ i, child n (choose i)) →
      (∀ y x, family n y x → index y < index x ∨
        (index y=index x ∧ family (choose (index x)) (address y) (address x))) →
      Constructor B family child n
  | product (first second : Q B → Q B) (a b : Q B) :
      VisibleMap B first → VisibleMap B second → child n a → child n b →
      (∀ y x, family n y x → family a (first y) (first x) ∨
        (first y=first x ∧ family b (second y) (second x))) →
      Constructor B family child n
  | power (word : Q B → Q B) (a : Q B) (W : WordSpec B (family a)) :
      VisibleMap B word → child n a → BinaryVisible B (family a) →
      (∀ x y z, family a x y → family a y z → family a x z) →
      (∀ x y, family a x y → ¬ family a y x) →
      (∀ y x, family n y x → Guard W (fun _ => True) (word y) (word x)) →
      Constructor B family child n

theorem constructorNoBad {family : Q B → Q B → Q B → Prop} {child : Q B → Q B → Prop}
    {n : Q B} (c : Constructor B family child n) (allChildren : ∀ m, child n m → NoBad B (family m)) :
    NoBad B (family n) := by
  cases c with
  | leaf none =>
    rintro ⟨_,⟨x,hx⟩,steps⟩
    obtain ⟨y,_,h⟩ := steps x hx
    exact none y x h
  | sum index address choose hi ha hc cmp =>
    exact NoBad.mono (dependentLexMapNoBad (u:=index) (v:=address) hi ha (natNoBad B)
      (fun i=>allChildren (choose i) (hc i))) cmp
  | product first second a b hf hs ha hb cmp =>
    exact NoBad.mono (dependentLexMapNoBad (u:=first) (v:=second) hf hs (allChildren a ha)
      (fun _=>allChildren b hb)) cmp
  | power word a W hv ha hr tr asymm cmp =>
    exact noBadPullback hv (exponentNoBad W hr (allChildren a ha) tr asymm) cmp

theorem badChild {family : Q B → Q B → Q B → Prop} {child : Q B → Q B → Prop}
    {n : Q B} (c : Constructor B family child n) (h : Bad B (family n)) :
    ∃ m, child n m ∧ Bad B (family m) := by
  apply Classical.byContradiction
  intro none
  exact constructorNoBad c (fun m hm hm' => none ⟨m,hm,hm'⟩) h

#print axioms noBadPullback
#print axioms paddedNoBad
#print axioms constructorNoBad
#print axioms badChild
end
end FiniteOrderAnalysis.HenkinOrderConstructors
