import Mathlib.Data.Nat.Pairing
import OrdinalAnalysisAdaptersBuchholzMathlib436.UExactMarker
import Mathlib.SetTheory.Cardinal.Regular
set_option autoImplicit false
set_option linter.style.haveILetI false
universe u
namespace ParameterFreeReaders.Buchholz.Relative
open Ordinal Set
open scoped Ordinal Cardinal
noncomputable section
def wordNatCode : Word Nat→Nat
  | .zero=>0
  | .atom x t=>2*Nat.pair x (wordNatCode t)+1
  | .pos i a t=>2*Nat.pair i (Nat.pair (wordNatCode a) (wordNatCode t))+2

theorem wordNatCodeInjective : Function.Injective wordNatCode := by
  intro a
  induction a with
  | zero=>
    intro b h
    cases b <;> simp [wordNatCode] at h ⊢
  | atom x t ih=>
    intro b h
    cases b with
    | zero=>simp [wordNatCode] at h
    | atom y u=>
      simp [wordNatCode] at h
      obtain ⟨he,ht⟩:=h
      subst y
      rw [ih ht]
    | pos i a u=>
      simp only [wordNatCode] at h;omega
  | pos i a t ia it=>
    intro b h
    cases b with
    | zero=>simp [wordNatCode] at h
    | atom y u=>simp only [wordNatCode] at h;omega
    | pos j b u=>
      have e : Nat.pair i (Nat.pair (wordNatCode a) (wordNatCode t))=
          Nat.pair j (Nat.pair (wordNatCode b) (wordNatCode u)) := by
        simp only [wordNatCode] at h;omega
      obtain ⟨hi,hpair⟩:=Nat.pair_eq_pair.mp e
      subst j
      obtain ⟨ea,et⟩:=Nat.pair_eq_pair.mp hpair
      rw [ia ea,it et]

theorem wordCountable {X : Type u} [Countable X] : Countable (Word X) := by
  obtain ⟨f⟩:=countable_iff_nonempty_embedding.mp (inferInstance : Countable X)
  exact (wordNatCodeInjective.comp (map_injective f.injective)).countable
theorem labelCountable {X : Type u} [Countable X] (r : X→X→Prop) : Countable (Label r) := by
  letI := wordCountable (X:=X)
  exact Function.Injective.countable (f:=fun l : Label r=>(l.n,l.data)) (by
    intro a b h
    cases a;cases b;cases h;rfl)
#print axioms labelCountable
end
end ParameterFreeReaders.Buchholz.Relative

namespace ClassicalBuchholz.URemainder
open Ordinal Set ParameterFreeReaders.Buchholz.Relative
open scoped Ordinal Cardinal
noncomputable section

theorem U_countableBelow (β : Set.Iio (ω₁:Ordinal.{0})) :
    Countable {l : Label (fun x y : Set.Iio (ω₁:Ordinal.{0})=>x.val<y.val) //
      ∀ x∈l.support,x.val<β.val} := by
  letI : Countable (Set.Iio β.val):= Cardinal.countable_Iio_of_lt_omega_one β.property
  letI := labelCountable (fun x y : Set.Iio β.val=>x.val<y.val)
  let choose (l : {l : Label (fun x y : Set.Iio (ω₁:Ordinal.{0})=>x.val<y.val) //
      ∀ x∈l.support,x.val<β.val}) :=
    Classical.choose (upLabelPreimage β.property l.val l.property)
  exact Function.Injective.countable (f:=choose) (by
    intro a b h
    apply Subtype.ext
    exact (Classical.choose_spec (upLabelPreimage β.property a.val a.property)).symm.trans
      ((congrArg (upLabel β.property) h).trans (Classical.choose_spec (upLabelPreimage β.property b.val b.property))))

variable {Tail : Type u} (s : Tail→List (Set.Iio (ω₁:Ordinal.{0})))
theorem combinedCountable (β : Set.Iio (ω₁:Ordinal.{0}))
    (ht : Countable {t : Tail // ∀ x∈s t,x.val<β.val}) :
    Countable {a : ELabel (ω₁:Ordinal.{0}) Tail // ∀ x∈a.support s,x.val<β.val} := by
  letI := U_countableBelow β
  letI := ht
  let f : {a : ELabel (ω₁:Ordinal.{0}) Tail // ∀ x∈a.support s,x.val<β.val}→
      Sum {l : Label (fun x y : Set.Iio (ω₁:Ordinal.{0})=>x.val<y.val) //
        ∀ x∈l.support,x.val<β.val} (Option {t : Tail // ∀ x∈s t,x.val<β.val}) :=
    fun ⟨a,h⟩=>match a with
    | .prefix l=>.inl ⟨l,h⟩
    | .separator=>.inr none
    | .tail t=>.inr (some ⟨t,h⟩)
  exact Function.Injective.countable (f:=f) (by
    intro a b h
    rcases a with ⟨a,ha⟩
    rcases b with ⟨b,hb⟩
    cases a <;> cases b <;> simp [f] at h
    all_goals cases h;rfl)
#print axioms U_countableBelow
#print axioms combinedCountable
end
end ClassicalBuchholz.URemainder
