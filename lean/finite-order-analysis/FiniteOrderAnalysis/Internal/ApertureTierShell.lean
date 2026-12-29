import GradedClocks.Internal.ApertureTierProofBudget
import FiniteOrderAnalysis.Internal.ApertureTierReport

/-! Separate the fixed graph-formula consumer from an arbitrary finite
proof. Only the written ledger of the submitted proof is variable
once the relation and source ceiling are fixed. -/
namespace Aperture.Tier.Source.Target
open Z3Source Bridge Descent
open Native.Ask (Check live ledger legacy report sourceGuard libraryCost)
open Scan (ht)
open Pure.Online (library)
open F3 (annotation)
open Pure.Oracle (E)

section
variable {Γ Δ : List Ty} {g : Nat} {m : E} {a b : Ty} (fee : Nat → Ty → Ty → Nat)

private def move (e : Δ = Γ) (p : Check g Γ m a) : Check g Δ m a := by rw [e]; exact p
private theorem moveFee (e : Δ = Γ) (p : Check g Γ m a) :
    ledger fee (move e p) = ledger fee p := by cases e; rfl

private def align (e : a = b) (p : Check g Γ m a) : Check g Γ m b := by rw [e] at p; exact p
private theorem alignFee (e : a = b) (p : Check g Γ m a) :
    ledger fee (align e p) = ledger fee p := by cases e; rfl

theorem weakenFee (d : Check g Γ m a) (tail : List Ty) :
    ledger fee (weaken d tail) = ledger fee d := by
  induction d generalizing tail with
  | ret | zero | succ | call | recN => rfl
  | lam _ ih | spec _ _ _ _ ih =>
    rw [weaken,ledger,ledger,ih]
  | bind _ _ ih jh => rw [weaken,ledger,ledger,ih,jh]
  | @gen Γ j m a v d ih =>
    change ledger fee (.gen (j := j) v (move (List.map_append ..)
      (weaken d (tail.map (rename (bump j)))))) = _
    rw [ledger,moveFee,ih]
    rfl
end

/-- The three fixed, proof-independent continuations. -/
def graphTail (n : Nat) (p : PR 2) :
    Check (ceiling n) [annotation (Positive.ty (Analysis.sentence p)),annotation Counter.Op]
      (.lam Analysis.body) (annotation (Positive.PreT p)) :=
  .lam (legacy (one n) (Analysis.bodyTyped p))
def guardTail (n : Nat) (p : PR 2) :
    Check (ceiling n) [annotation (Positive.PreT p),annotation Counter.Op]
      (.lam (.bind (.lam (.lam (Positive.handler p))) (.call 2 0))) (annotation Counter.Pre) :=
  .lam (.bind (a := annotation (Positive.GuardT p))
    (.lam (.lam (legacy (one n) (Positive.handlerTyped p))))
    (.call (a := annotation (Positive.GuardT p)) rfl rfl))
def answerTail (n : Nat) (p : PR 2) :
    Check (ceiling n) [annotation Counter.Pre,annotation Counter.Op]
      (.bind (.lam (.lam (Counter.respond p))) (.call 1 0)) .ground :=
  .bind (a := annotation Counter.Guard) (.lam (.lam (legacy (one n) (Counter.respondTyped p))))
    (.call (a := annotation Counter.Guard) rfl rfl)

private def frame (a b : Ty) (x y : Nat) := max (max (ht a) (ht b)) (max x y)

def shell (n : Nat) (p : PR 2) (x : Nat) :=
  let a := annotation (Positive.ty (Analysis.sentence p))
  let b := annotation (Positive.PreT p)
  let c := annotation Counter.Pre
  frame c .ground (frame b c (frame a b x (live (graphTail n p))) (live (guardTail n p)))
    (live (answerTail n p))

variable {n : Nat} (i : Input n)

theorem oracleLedger :
    live (oracle i).typed = shell n i.code (live (proofTerm i).typed) := by
  change shell n i.code (ledger (fun j x b => Scan.scan j 0 x b)
    (align (agreesTy (OpenLK.Model.Shared.target i.code))
      (weaken (proofTerm i).typed [annotation Counter.Op]))) = _
  rw [alignFee,weakenFee]
  rfl

section
variable {Δ : List Syntax.Proper} {v b} {g h : Nat}

private theorem adjustment (fee : Nat → Ty → Ty → Nat)
    {Γ : List Ty} {m : E} {a b : Ty} (e : a = b)
    (p : Check g Γ m a) (eq : Check g Γ m b = Check g Γ m a) :
    ledger fee (eq.mpr p) = ledger fee p := by subst b; rfl

theorem legacyFee (fee : Nat → Ty → Ty → Nat) (p : Pure.Oracle.Check Δ v b)
    (hg : 1 ≤ g) (hh : 1 ≤ h) :
    ledger fee (legacy hg p) = ledger fee (legacy hh p) := by
  induction p with
  | ret | zero | succ | call | recN => rfl
  | @lam Γ m a b d ih =>
    exact congrArg (max (ht (annotation (.arr a b)))) ih
  | @bind Γ m b a c u t ih jh =>
    exact congrArg (max (max (ht (annotation a)) (ht (annotation c))))
      (congr (congrArg max ih) jh)
  | @gen Γ op m a w d ih =>
    have e := (F3.context Γ op).symm
    have lm := moveFee fee e (legacy hg d)
    have rm := moveFee fee e (legacy hh d)
    exact congrArg (max (ht (annotation (.all op a)))) (lm.trans (ih.trans rm.symm))
  | @spec Γ m a x w d ih =>
    rw [legacy,legacy]
    rw [adjustment fee (F3.specialized x a),adjustment fee (F3.specialized x a)]
    exact congrArg (max (fee (F3.level x.operator) (annotation x.body) (annotation a))) ih
end

section
variable {g h : Nat} {Γ : List Ty} {t u : E} {a b : Ty}

private theorem sameLam (p : Check g (a::Γ) t b) (q : Check h (a::Γ) t b)
    (e : live p = live q) : live (.lam p) = live (.lam q) :=
  congrArg (max (ht (.arr a b))) e

private theorem sameBind (p : Check g Γ t a) (q : Check h Γ t a)
    (w : Check g (a::Γ) u b) (z : Check h (a::Γ) u b)
    (e : live p = live q) (f : live w = live z) :
    live (.bind p w) = live (.bind q z) :=
  congrArg (max (max (ht a) (ht b))) (congr (congrArg max e) f)

private theorem graphStable (n m : Nat) (p : PR 2) :
    live (graphTail n p) = live (graphTail m p) :=
  sameLam _ _ (legacyFee _ (Analysis.bodyTyped p) _ _)
private theorem guardStable (n m : Nat) (p : PR 2) :
    live (guardTail n p) = live (guardTail m p) := by
  unfold guardTail
  refine sameLam _ _ (sameBind _ _ _ _ (sameLam _ _ (sameLam _ _ ?_)) rfl)
  exact legacyFee _ _ _ _
private theorem answerStable (n m : Nat) (p : PR 2) :
    live (answerTail n p) = live (answerTail m p) := by
  unfold answerTail
  refine sameBind _ _ _ _ (sameLam _ _ (sameLam _ _ ?_)) rfl
  exact legacyFee _ _ _ _
end

def consumer (p : PR 2) := shell 3 p 0

private theorem slide (a b : Ty) (x u v : Nat) :
    frame a b (max x u) v = max x (frame a b u v) := by
  simp only [frame,Nat.max_assoc,Nat.max_left_comm,Nat.max_comm]

theorem shellIdentity (n : Nat) (p : PR 2) (x : Nat) :
    shell n p x = max x (consumer p) := by
  dsimp only [consumer,shell]
  rw [graphStable n 3,guardStable n 3,answerStable n 3,
    ← slide,← slide,← slide,Nat.max_zero]

theorem splitLedger :
    live (oracle i).typed = max (live (proofTerm i).typed) (consumer i.code) :=
  (oracleLedger i).trans (shellIdentity _ _ _)

/-- This equality is on the actual accepted proof and the fixed target
consumer. No post-hoc test on the typing is assumed. -/
theorem writtenLedger :
    live (oracle i).typed = max (report (proofTerm i).typed) (consumer i.code) := by
  rw [splitLedger,(Native.Ask.directCosts _ (proofTerm i).simple).2]

end Aperture.Tier.Source.Target
