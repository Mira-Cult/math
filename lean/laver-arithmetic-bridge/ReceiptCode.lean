import GradedClocks.MarkerAddress

/-! Exact order isomorphism of the actual least-receipt code block
and its index-word tree, without the two old seed numbers. -/
namespace NativeQuery.ReceiptCode
open Aperture.MarkerAddress

def wordAt (n : Nat) : Aperture.KB.Word := indexWord (decodePath (n+2))
def legal (M : Interface) (q n : Nat) : Prop :=
  valid M q (decodePath (n+2)) = true

def validWord (M : Interface) (q : Nat) (w : Aperture.KB.Word) : Prop :=
  ∃ p : Path, valid M q p = true ∧ indexWord p = w

def paddingOrder (M : Interface) (q a b : Nat) : Bool :=
  beforeCode M q (a+2) (b+2)

theorem rawAddressRoundtrip (p : Path) : decodePath (rawWord p+2) = p :=
  pathRoundtrip p

theorem rawCodeRoundtrip (n : Nat) : rawWord (decodePath (n+2)) = n := by
  have e := numberRoundtrip (n+2) (by omega)
  change rawWord (decodePath (n+2)) + 2 = n+2 at e
  omega

theorem wordValid (M : Interface) (q n : Nat) (h : legal M q n) :
    validWord M q (wordAt n) :=
  ⟨_,h,rfl⟩

theorem wordInjective (M : Interface) (q a b : Nat) (ha : legal M q a)
    (hb : legal M q b) (h : wordAt a = wordAt b) : a = b := by
  have e := canonicalPath M q _ _ ha hb h
  simpa only [rawCodeRoundtrip] using congrArg rawWord e

theorem wordSurjective (M : Interface) (q : Nat) (w : Aperture.KB.Word)
    (hw : validWord M q w) : ∃ n, legal M q n ∧ wordAt n = w := by
  obtain ⟨p,hp,he⟩ := hw
  exact ⟨rawWord p,by simpa only [legal,rawAddressRoundtrip] using hp,
    by simpa only [wordAt,rawAddressRoundtrip] using he⟩

theorem comparison (M : Interface) (q a b : Nat) (ha : legal M q a)
    (hb : legal M q b) :
    paddingOrder M q a b = Aperture.KB.before (wordAt a) (wordAt b) := by
  have ha' : validCode M q (a+2) = true := by
    simp only [validCode,show ¬ a+2 < 2 by omega,decide_false,Bool.false_or]
    exact ha
  have hb' : validCode M q (b+2) = true := by
    simp only [validCode,show ¬ b+2 < 2 by omega,decide_false,Bool.false_or]
    exact hb
  simp [paddingOrder,beforeCode,ha',hb',wordAt,show ¬ a+2<2 by omega,
    show ¬ b+2<2 by omega]

theorem invalidFirst (M : Interface) (q a b : Nat) (ha : ¬legal M q a)
    (hb : legal M q b) : paddingOrder M q a b = true := by
  have ha' : validCode M q (a+2) = false := by
    simp only [validCode,show ¬ a+2 < 2 by omega,decide_false,Bool.false_or]
    cases e : valid M q (decodePath (a+2)) <;> simp_all [legal]
  have hb' : validCode M q (b+2) = true := by
    simp only [validCode,show ¬ b+2 < 2 by omega,decide_false,Bool.false_or]
    exact hb
  simp [paddingOrder,beforeCode,ha',hb']

theorem invalidNumeric (M : Interface) (q a b : Nat) (ha : ¬legal M q a)
    (hb : ¬legal M q b) :
    paddingOrder M q a b = decide (a < b) := by
  have invalid (n : Nat) (h : ¬legal M q n) : validCode M q (n+2) = false := by
    simp only [validCode,show ¬ n+2 < 2 by omega,decide_false,Bool.false_or]
    cases e : valid M q (decodePath (n+2)) <;> simp_all [legal]
  simp [paddingOrder,beforeCode,invalid a ha,invalid b hb]

/-- Bijection on valid code block and exact index-word comparison; no
numerical payload or seed point survives the word projection. -/
theorem indexWordOrderIso (M : Interface) (q : Nat) :
    (∀ n, legal M q n → validWord M q (wordAt n)) ∧
    (∀ a b, legal M q a → legal M q b → wordAt a = wordAt b → a = b) ∧
    (∀ w, validWord M q w → ∃ n, legal M q n ∧ wordAt n = w) ∧
    (∀ a b, legal M q a → legal M q b →
      paddingOrder M q a b = Aperture.KB.before (wordAt a) (wordAt b)) :=
  ⟨wordValid M q, wordInjective M q, wordSurjective M q, comparison M q⟩

#print axioms indexWordOrderIso
#print axioms invalidFirst
#print axioms invalidNumeric
end NativeQuery.ReceiptCode
