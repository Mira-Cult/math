import StockSponsorSourceWordTyped
import StockSponsorNumericalOmega

/-! Proof-number syntax reflection and the original contradiction checker
for arbitrary numerical input. No Lean Pf value is a runtime input, and
no success theorem for a malformed projection-based infer is assumed. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsorOriginalRawProof
open Aperture.Bridge (PR test)
open Aperture.Code (unary one eqIf chooseZero constant inc pair runInc runPair)
open StockIndexedUnifiedPRPaint (pushPR runPush)
open Aperture.Batch (encode)
open Aperture.KB (pack)
open StockSponsorSourceWordCheck (parsePR)
open StockSponsorSourceWordTyped (acceptProof)
open StockSponsor.Static (code fromProof support_run admission)
open StockSponsor.Number (FomegaPR Good Declines contradiction_descent FomegaPR_delivery)
open StockSponsor (uniformCheck)
open StockIndexedUnifiedBadTotal (contradiction)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (proof node seq form term number)
open StockIndexedSourcePREquality (seqInj)
open Z3Source

def admitPR : PR 1 := fromProof admission.out.pr

theorem admit_exact (p : Pf) : unary admitPR (proof p) = code (uniformCheck p) := by
  rw [admitPR,support_run,admission.out.run]
  rfl

def codeGoal : Nat := code (some contradiction)


theorem goalMatch (q : Option Seq) (r : Seq) :
    code q = code (some r) ↔ q = some r := by
  cases q with
  | none =>
    have bad : (0 : Nat) ≠ code (some r) := by
      change 0 ≠ code r +1
      exact Nat.ne_of_lt (Nat.succ_pos (code r))
    change 0 = code (some r) ↔ none = some r
    simp [bad]
  | some q =>
    change code q+1 = code r+1 ↔ some q = some r
    constructor
    · intro h
      exact congrArg some (seqInj (Nat.add_right_cancel h))
    · intro h
      cases h
      rfl

def packed : List (PR 1) → PR 1
  | [] => .zero
  | x::xs => pushPR x (packed xs)

theorem packed_run (xs : List (PR 1)) (w : Nat) :
    unary (packed xs) w = pack (xs.map fun x => unary x w) := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    unfold unary packed
    rw [runPush]
    change encode (unary h w) (unary (packed t) w)+1 = _
    rw [ih]
    rfl

def constructor (tag : Nat) (xs : List (PR 1)) : PR 1 :=
  inc (pair (constant tag) (packed xs))

theorem constructor_run (tag : Nat) (xs : List (PR 1)) (w : Nat) :
    unary (constructor tag xs) w = node tag (xs.map fun x => unary x w) := by
  unfold unary constructor
  rw [runInc,runPair]
  change encode (unary (constant tag) w) (unary (packed xs) w)+1 = _
  rw [Aperture.Code.constEq,packed_run]
  rfl

def zeroTerm : PR 1 := constructor 0 [constructor 1 []]
def oneTerm : PR 1 := constructor 0 [constructor 2 [constructor 1 []]]
def equation : PR 1 := constructor 1 [.zero,zeroTerm,oneTerm]
def goalPR : PR 1 := inc (packed [.zero,packed [equation]])

theorem goal_run (w : Nat) : unary goalPR w = codeGoal := by
  unfold unary goalPR
  rw [runInc]
  change unary (packed [.zero,packed [equation]]) w +1 = _
  rw [packed_run]
  simp only [List.map_cons,List.map_nil,packed_run,equation,zeroTerm,oneTerm,constructor_run]
  rfl

def provesPR : PR 1 :=
  eqIf (parsePR .proof) (constant 1) (eqIf admitPR goalPR (constant 1) .zero) .zero

theorem proves_fields (w : Nat) : unary provesPR w = 1 ↔
    unary (parsePR .proof) w = 1 ∧ unary admitPR w = codeGoal := by
  rw [provesPR,Aperture.Code.ifEq,Aperture.Code.constEq,Aperture.Code.ifEq,
    goal_run,Aperture.Code.constEq]
  have z : unary (.zero : PR 1) w = 0 := rfl
  rw [z]
  by_cases a : unary (parsePR .proof) w = 1 <;>
    by_cases b : unary admitPR w = codeGoal <;> simp [a,b]

theorem proves_exact (w : Nat) :
    unary provesPR w = 1 ↔ ∃ p : Pf, proof p = w ∧
      ∃ k, infer (Ctx.empty k) p = some contradiction := by
  rw [proves_fields,acceptProof]
  constructor
  · rintro ⟨⟨p,rfl⟩,h⟩
    rw [admit_exact,show codeGoal = code (some contradiction) from rfl,goalMatch] at h
    exact ⟨p,rfl,(Support.finiteSupport p contradiction).mp h⟩
  · rintro ⟨p,rfl,h⟩
    exact ⟨⟨p,rfl⟩,by
      rw [admit_exact,show codeGoal = code (some contradiction) from rfl,goalMatch]
      exact (Support.finiteSupport p contradiction).mpr h⟩

theorem raw_descent (w n : Nat) (h : unary provesPR w = 1) :
    Good (test FomegaPR w n) ∧ Declines (test FomegaPR w (n+1)) (test FomegaPR w n) := by
  obtain ⟨p,rfl,ok⟩ := (proves_exact w).mp h
  have e := FomegaPR_delivery p ok n
  exact ⟨e.2.2.1,e.2.2.2.1⟩

#print axioms proves_exact
#print axioms raw_descent
end StockSponsorOriginalRawProof
