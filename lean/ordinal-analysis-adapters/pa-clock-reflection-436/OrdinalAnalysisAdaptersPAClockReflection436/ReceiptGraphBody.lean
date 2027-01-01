import OrdinalAnalysisAdaptersPAClockReflection436.PRGraphSigma
import OrdinalAnalysisAdaptersPAClockReflection436.PRGraphSoundModel
import L2Logic.Pi11AccessibilityPR
import PASigmaReceiptModel436.UniformConstructors

/-! Fixed graph template with a dynamic numeral in a free slot, for
literal reverse reflection. The term code and receipt extraction do not
use the standard truth predicate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge SigmaWitness
open PALogic.PRRepresentation
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.Model.General
open scoped Aperture.PRA.Packed
variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]

def binderMax : Body→Nat
  | .eq .. | .lt .. | .negEq .. | .negLt .. => 0
  | .and p q | .or p q => max (binderMax p) (binderMax q)
  | .ex x p | .bAll x _ p _ => max x (binderMax p)

theorem noBinderSafe (x y : Nat) (p : Body) (hy : binderMax p<y)
    (h : SafeSubst y (.var x) p.form) : NoBinder x p := by
  induction p with
  | eq | lt | negEq | negLt => trivial
  | and p q ih jh =>
    change SafeSubst y (.var x) p.form ∧ SafeSubst y (.var x) q.form at h
    exact ⟨ih (lt_of_le_of_lt (Nat.le_max_left ..) hy) h.1,jh (lt_of_le_of_lt (Nat.le_max_right ..) hy) h.2⟩
  | or p q ih jh =>
    change SafeSubst y (.var x) p.form ∧ SafeSubst y (.var x) q.form at h
    exact ⟨ih (lt_of_le_of_lt (Nat.le_max_left ..) hy) h.1,jh (lt_of_le_of_lt (Nat.le_max_right ..) hy) h.2⟩
  | ex z p ih =>
    change z=y ∨ (z∉(Term.var x).vars ∧ SafeSubst y (.var x) p.form) at h
    have hzy : z<y := lt_of_le_of_lt (Nat.le_max_left ..) hy
    have hh:=h.resolve_left (Nat.ne_of_lt hzy)
    exact ⟨by simpa [Term.vars] using hh.1,ih (lt_of_le_of_lt (Nat.le_max_right ..) hy) hh.2⟩
  | bAll z b p fresh ih =>
    change z=y ∨ (z∉(Term.var x).vars ∧ (True ∧ SafeSubst y (.var x) p.form)) at h
    have hzy : z<y := lt_of_le_of_lt (Nat.le_max_left ..) hy
    have hh:=h.resolve_left (Nat.ne_of_lt hzy)
    exact ⟨by simpa [Term.vars] using hh.1,ih (lt_of_le_of_lt (Nat.le_max_right ..) hy) hh.2.2⟩

/-- A genuinely fixed Body witness of the original source graph
compiler, with small parameter slot x capture-free. -/
theorem graphBodyExists {k : Nat} (p : PR k) (ts : Fin k→Term) (out : Term)
    (x : Nat) (hx : x<11) :
    ∃ b : Body, b.form=compile p ts out ∧ NoBinder x b := by
  obtain ⟨b,hb⟩ := (sigmaExact _).mp (compileSigma p ts out)
  refine ⟨b,hb,?_⟩
  apply noBinderSafe x (binderMax b+1) b (Nat.lt_succ_self _)
  rw [hb]
  exact compileSafeSmall p _ _ hx ts out

/-- Direct arbitrary-PRA graph equation extracted from a truth receipt
of the literal dynamic numeral-substituted graph code. The witness slot
environment is exactly the one recognized by the original receipt ABI. -/
theorem graphReceiptValue {k : Nat} (p : PR k) (ts : Fin k→Term) (out : Term)
    (b : Body) (hb : b.form=compile p ts out) (x : Nat) (hn : NoBinder x b)
    (n e r : M)
    (h : at3 verifyPR (pairN (at1 formHeightPR (bodySubM x n b)) (bodySubM x n b)) e r=O) :
    Aperture.PRA.eval p (fun i=>termValueM ((packedEnv e).update x n) (ts i))=
      termValueM ((packedEnv e).update x n) out := by
  -- This projects only the truth, exact raw formula and exact environment
  -- guards; no standard-Nat interpretation of the numeral is used.
  obtain ⟨_,hm,hf,he,ha⟩ := (verifyDynamicExact _ _ _).mp h
  rw [sndPair] at hf
  have hg : RawHas (bodySubM x n b) e := ⟨r,ha,hm,hf,he⟩
  have ht := bodySubSound x n b hn e hg
  rw [hb] at ht
  exact PALogic.PRRepresentation.Model.compileSoundM p ts out _ ht

#print axioms graphReceiptValue
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
