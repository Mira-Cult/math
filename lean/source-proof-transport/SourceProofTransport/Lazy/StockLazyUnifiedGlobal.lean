import SourceProofTransport.Lazy.StockLazyUnifiedLogicalTotal
import SourceProofTransport.Lazy.StockLazyUnifiedLeafTotal
import SourceProofTransport.Lazy.StockLazyUnifiedTheory
import SourceProofTransport.Lazy.StockLazyUnifiedSafe

set_option warningAsError true

namespace StockLazyUnifiedFront
open Z3Source RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root asRule)
open StockLazyShellLocal (Handle Leaf)
open StockLazyUnifiedCommand StockLazyUnifiedCell
open StockArithmeticTerminal (badRoof)

def Head.Compiled {R : Root} {k : Nat} {F : Frame} : Head R k F → Prop
  | .uncompiled .. => False
  | _ => True

theorem Head.compiled_paint {R : Root} {k : Nat} {F : Frame} (h : Head R k F)
    (known : h.Compiled) (ρ : StockScopeReady.Ren k) : (h.paint ρ).Compiled := by
  cases h <;> exact known

theorem Head.compiled_cast {R : Root} {k : Nat} {F D : Frame} (h : Head R k F)
    (known : h.Compiled) (eq : F = D) : (h.cast eq).Compiled := by
  cases eq
  cases h <;> exact known

theorem authoredCompiled {R : Root} {k : Nat} {F : Frame} (hk : 1 < k) (p : Handle R k F) :
    (originalHead hk p).Compiled := by
  cases src : asRule p.source.cursor.proof with
  | none =>
    let g : Env (Code R k) k F F := Env.seed F
    obtain ⟨q,actual⟩ := allSourceLogical hk p g src
    cases hh : originalHead hk p with
    | rule | ident | demand | guard => trivial
    | uncompiled =>
      have h : revealHead hk (.authored p) = originalHead hk p := rfl
      simp only [next,h,hh] at actual
      contradiction
  | some t =>
    have isTheory : (asRule p.source.cursor.proof).isSome = true := by rw [src]; rfl
    obtain ⟨leaf,actual⟩ := originalLeafTotal p isTheory
    rw [exactTheoryHead hk p isTheory leaf actual]
    exact True.intro

theorem selectedCompiled {R : Root} {k : Nat} {F : Frame} (hk : 1 < k) (p : Code R k F) :
    (revealHead hk p).Compiled := by
  induction p with
  | authored h => exact authoredCompiled hk h
  | paint r t ih => exact Head.compiled_paint _ ih r
  | cast h _ ih => exact Head.compiled_cast _ ih h
  | _ => trivial

def Result.Proper {R : Root} {k : Nat} {C : Frame} : Result R k C → Prop
  | .uncompiled .. => False
  | _ => True

theorem nextTotal {R : Root} {k : Nat} {C : Frame} (hk : 1 < k) (x : Cmd (Code R k) k C) :
    (next hk x).Proper := by
  cases x with
  | exec p g =>
    have own := selectedCompiled hk p
    cases h : revealHead hk p with
    | rule | ident | demand | guard => simp only [next,h,Result.Proper]
    | uncompiled => rw [h] at own; contradiction
  | _ => trivial

inductive BadOutcome (R : Root) (k : Nat) (C : Frame) : BadResult R k C → Prop where
  | advances (D : Frame) (q : Cmd (Code R k) k D) (h : badRoof (bracket D) = true) :
      BadOutcome R k C (.step D q h)
  | waitsTheory (p : Pending R k C)
      (ready : ∃ q, p.attempt StockAllTheoryReadyUnified.policy = some q) :
      BadOutcome R k C (.pending p)
  | waitsGuard {F D : Frame} (p : Guard R k F) (m : Mount k F D) (ρ : Env (Code R k) k C D) :
      BadOutcome R k C (.guard p m ρ)

/-- No hidden source error, erased terminal, or data-dependent held
case. Every admitted typed theory task also has its real provider result. -/
theorem allSourceBadAdvance {R : Root} {k : Nat} {C : Frame} (hk : 1 < k)
    (x : Cmd (Code R k) k C) (old : badRoof (bracket C) = true) :
    BadOutcome R k C (nextBad hk x old) := by
  have proper := nextTotal hk x
  cases run : next hk x with
  | act a =>
    simpa only [nextBad,run] using
      (BadOutcome.advances (C:=C) (a.badSuccessor old).1 (a.badSuccessor old).2.1 (a.badSuccessor old).2.2)
  | pending p =>
    simpa only [nextBad,run] using BadOutcome.waitsTheory p (p.originalPolicyTotal hk)
  | guard p m e =>
    simpa only [nextBad,run] using BadOutcome.waitsGuard p m e
  | uncompiled => rw [run] at proper; contradiction

theorem sourceSeededBadAdvance {R : Root} {k : Nat} {C : Frame} (hk : 1 < k)
    (x : Cmd (Code R k) k C) (rooted : StockLazyUnifiedSafe.Reached hk x)
    (old : badRoof (bracket C) = true) :
    StockLazyUnifiedSafe.Strong x ∧ BadOutcome R k C (nextBad hk x old) :=
  ⟨StockLazyUnifiedSafe.reachedStrong rooted,allSourceBadAdvance hk x old⟩

#print axioms allSourceBadAdvance
#print axioms sourceSeededBadAdvance
end StockLazyUnifiedFront
