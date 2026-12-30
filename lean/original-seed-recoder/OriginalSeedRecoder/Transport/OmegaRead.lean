import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.OmegaMoveRules
namespace Aperture.PRA.Finite.Expr
open Bridge Code
open Exec (flip gapAt linkAt liftAt pin eqv eqvHit eqvMiss less)
open BoolCode
variable {M : Type} [Ops M] [Model M]

/-! One-layer symbolic read for a hit. The only recursive operation
after reading a quotation is ordinary movement on the result. -/

def reveal (a : M) := opened (lo (lo a)) (hi a)
def pullN (d c z x y : M) :=
  both (test x (tagged c z (lo x)))
    (both (either (test c Z) (no (test z Z)))
      (both (test (lo x) (args (name (lo (lo (lo x)))) (hi (lo x))))
        (movingN d (Exec.pin c z) Z (reveal (lo x)) y)))
def pull (d c z x y : M) := pullN d c z x y = O

@[omega_quote] theorem qNameExpr (a : PR 1) (v : M) :
    at1 (name a) v = name (at1 a v) := by simp only [name,omega_quote]
@[omega_quote] theorem qArgsExpr (a b : PR 1) (v : M) :
    at1 (args a b) v = args (at1 a v) (at1 b v) := by simp only [args,omega_quote]
declare_model_quote qReveal for reveal [a] at v unfolding [reveal, opened, Printer.plug, Printer.act]
declare_model_quote qPull for pullN [d, c, z, x, y] at v

variable {d c z x y : M}

theorem pullIff : pull d c z x y ↔
    x = tagged c z (lo x) ∧ (c = Z ∨ z ≠ Z) ∧
    read (lo x) (reveal (lo x)) ∧ moving d (Exec.pin c z) Z (reveal (lo x)) y := by
  simp only [pull,pullN,both_iff,either_iff,no_iff,Ne,test_iff,read,reveal,moving,and_true]

theorem pullTag {a : M} : pull d c z (tagged c z a) y ↔
    (c = Z ∨ z ≠ Z) ∧ ∃ b, read a b ∧ moving d (Exec.pin c z) Z b y := by
  rw [pullIff,tagged,loTree,tagged,and_iff_right rfl]
  constructor
  · rintro ⟨v,k,e⟩;exact ⟨v,_,k,e⟩
  · rintro ⟨v,b,k,e⟩
    have eq : b = reveal a := k.2
    rw [eq] at k e
    exact ⟨v,k,e⟩

theorem pullIntro {a b : M} (v : c = Z ∨ z ≠ Z)
    (k : read a b) (e : moving d (Exec.pin c z) Z b y) :
    pull d c z (tagged c z a) y := pullTag.mpr ⟨v,b,k,e⟩

theorem pullPlug (p : pull d c z x y) (i a : M) :
    pull d c z (machine.plug x i a) (machine.plug y i a) := by
  obtain ⟨u,v,k,e⟩ := pullIff.mp p
  rw [u,plugTagged]
  exact pullIntro v (readPlug k i a) (movingPlug e i a)

theorem validNZ (p : valid x) : x ≠ Z := by
  intro f;rw [f] at p;exact mobZero _ p

theorem pullBound (p : pull d c z x y) :
    valid x ∧ valid y ∧ height x ≤ₚ d ∧ height y ≤ₚ d := by
  obtain ⟨u,_,_,e⟩ := pullIff.mp p
  have v := movingOutput e
  rw [u,heightTagged]
  exact ⟨(mobileTagged ..).mpr (.inr (Equations.nz _)),v.1,leZ _,v.2⟩

#print axioms pullPlug
#print axioms pullBound
end Aperture.PRA.Finite.Expr
