import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressLeastPath
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
open Aperture.Bridge Aperture.PRA UniformHenkin PRSource
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local instance instOpsOpenProgressSkolemTuple : Ops M := modelOps parity s
local instance instModelOpenProgressSkolemTuple : Model M := modelPRA parity s

theorem litLt (j k : Nat) (h : j<k) : (lit j : M)<ₚlit k := by
  induction k with
  | zero=>omega
  | succ k ih=>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h|h
    · exact leTrans (ih h) (leStep _)
    · subst j
      exact leR _

def packUniversal (U : Nat→M) : Nat→M
  | 0=>Z
  | k+1=>pathPush parity s (packUniversal U k) (U k)

theorem packWidth (U : Nat→M) (k : Nat) : width (packUniversal parity s U k)=lit k := by
  induction k with
  | zero=>exact widthNil
  | succ k ih=>change width (pathPush parity s (packUniversal parity s U k) (U k))=lit (k+1); rw [pathPushWidth,ih];rfl

theorem packSlot (U : Nat→M) (j k : Nat) (h : j<k) :
    slot (lit j) (packUniversal parity s U k)=U j := by
  induction k with
  | zero=>omega
  | succ k ih=>
    change slot (lit j) (pathPush parity s (packUniversal parity s U k) (U k))=U j
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h|h
    · rw [pathPushOld parity s _ _ _ (by rw [packWidth];exact litLt parity s j k h)]
      exact ih h
    · subst j
      rw [←packWidth parity s U k,pathPushLast]

#print axioms packWidth
#print axioms packSlot
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
