import NativeFiniteScope
import NativeChurchBuilders
import NativeSelectedSemantics

/-! A finite rank n is represented by exactly n ignored queries.
No source-proof search is needed in the initial numerical block. -/
namespace NativeQuery.NativeFiniteReader
open NativeLongAsk NativeLazyReceipt
open NativeTypedBuilders NativeChurchBuilders NativeSelectedSemantics
open AddressedTypeTranslation NativeReaderClosedness
open NativeLongAsk.FinitePlan.Numeric

def raw : Nat → NativeLongAsk.Term
  | 0 => NativeLongAsk.numeral 0
  | n+1 => .ask (.lam CN ((raw n).ren (·+1)))

def script (g : Nat) (n : Nat) : Tm g [] [] CN :=
  match n with
  | 0 => NativeChurchBuilders.numeral 0
  | n+1 => Tm.ask (Tm.lam (cnKind _ _) ((script g n).weak CN))

theorem scriptTerm (g n : Nat) : (script g n).term = raw n := by
  induction n with
  | zero => exact numeralBuilderTerm _
  | succ n ih => change Term.ask (.lam CN ((script g n).term.ren (·+1))) = _
                 rw [ih]; rfl

theorem rawTyped (g n : Nat) : RawTypedFwd (g+2) (fun _=>0) [] (raw n) CN ∧
    tmScoped 0 0 (raw n) := by
  rw [←scriptTerm g n]
  exact closedFromFinite (script g n).typed

theorem rawQuiet (n : Nat) : ∀ u, ¬Selected (raw n) none u := by
  cases n with
  | zero =>
    intro u h
    change Selected (NativeLongAsk.numeral 0) none u at h
    cases h
  | succ n =>
    intro u h
    change Selected (.ask (.lam CN ((raw n).ren (·+1)))) none u at h
    cases h with
    | ask h => cases h

theorem rawMacro (n reply : Nat) :
    ∃ v, Selected (raw (n+1)) (some reply) v ∧ Silent v (raw n) := by
  refine ⟨_,.reply reply (.lam _ _),?_⟩
  have h := silentBeta CN ((raw n).ren (·+1))
    (Value.gen _ _ : Value (NativeLongAsk.numeral reply))
  rw [plugLift] at h
  exact h

#print axioms rawTyped
#print axioms rawQuiet
#print axioms rawMacro
end NativeQuery.NativeFiniteReader
