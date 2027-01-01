import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.OrdinaryCutProofSelector
import ArithmeticCodingMathlib.CertifiedSearchComputability
import ArithmeticCodingMathlib.SyntaxPR
import PrimitiveDescent.Internal.PRDescentReviewChecker

/-! Primitive-recursive accepted-proof guard, including the original
normalization of arbitrary raw proof indices. This isolates the
remaining numerical formula-code generation obligation. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open Aperture.Code Aperture.Bridge Aperture.Formula Z3Source
open NativeQuery.NativeCertificateSearch
open Aperture.Graded.PrimitiveDescent.Walk
open Aperture.ComputabilityBridge
open ModelTraversal

attribute [local irreducible] DescentReview.Q.inferAt DescentReview.Q.normProof DescentReview.Q.emptyCtx
def normalizedInferPR : PR 1 :=
  DescentReview.Q.inferAt (DescentReview.Q.emptyCtx (left arg))
    (via DescentReview.Q.normProof (right arg))

theorem normalizedInferExact (k j : Nat) :
    unary normalizedInferPR (Aperture.Batch.encode k j) =
      DescentReview.Q.ans (infer (Ctx.empty k) (decodedProof j)) := by
  unfold normalizedInferPR
  apply DescentReview.Q.inferAt_ok
  · rw [DescentReview.Q.emptyCtx_ok]
    simp only [clock_code]
  · rw [oneE]
    simp only [clock_code]
    exact DescentReview.Q.normProof_ok j (j+1) (Nat.lt_succ_self _)

theorem normalizedInferPrim : Primrec₂ (fun k j => unary normalizedInferPR (Aperture.Batch.encode k j)) := by
  have H : Primrec (unary normalizedInferPR) := (unaryPrim normalizedInferPR).of_eq fun n => by
    unfold unary
    congr 1
    funext i
    exact Fin.cases rfl (fun j=>j.elim0) i
  exact H.comp pairPrim

def guard (p : Nat × Nat) (j : Nat) : Bool :=
  unary normalizedInferPR (Aperture.Batch.encode p.1 j) == (p.2+1)

theorem guardExact (k : Nat) (s : Seq) (j : Nat) :
    guard (k,sequent s) j = decide (infer (Ctx.empty k) (decodedProof j)=some s) := by
  unfold guard
  rw [normalizedInferExact]
  cases h : infer (Ctx.empty k) (decodedProof j) with
  | none => simp [DescentReview.Q.ans]
  | some a =>
    simp only [DescentReview.Q.ans, Nat.add_right_cancel_iff, beq_iff_eq, Option.some.injEq]
    by_cases e : a=s
    · subst a; simp
    · have ne : sequent a ≠ sequent s := by
        intro h
        apply e
        simpa only [DescentReview.Read.readSeq_ok] using congrArg DescentReview.Read.readSeq h
      simp [e,ne]

theorem guardPrim : Primrec₂ guard := by
  unfold guard
  exact Primrec.beq.comp (normalizedInferPrim.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))

attribute [local irreducible] paddedActual formula leastSearch guard

/-- An explicit generated target code is enough for computable accepted
proof selection. The exact acceptance predicate includes normalizing
noncanonical numerical proof indices before inference. -/
theorem searchForTargetComputable {α : Type*} [Primcodable α]
    (f : α → Nat × Nat) (hf : Computable f)
    (h : ∀ x, ∃ j, guard (f x) j = true) :
    Computable (fun x => leastSearch (guard (f x)) (h x)) :=
  leastSearchComputable (show Computable₂ (fun x j=>guard (f x) j) from
    guardPrim.to_comp.comp (hf.comp Primrec.fst.to_comp) Primrec.snd.to_comp) h

def cutTargetCode (p : Nat × Nat) : Nat × Nat :=
  (p.1+2,sequent ⟨[],[WO (formula (paddedActual p.1 p.2))]⟩)

theorem cutTargetGuard (p : Nat × Nat) (j : Nat) :
    guard (cutTargetCode p) j = decide (Accepts (p.1+2) (paddedActual p.1 p.2) j) := by
  unfold cutTargetCode Accepts
  exact guardExact _ _ _

theorem cutTargetGuardExists (p : Nat × Nat) : ∃ j, guard (cutTargetCode p) j=true := by
  obtain ⟨j,hj⟩ := enumerated (actualFixedCutStock p.1 p.2)
  exact ⟨j,(cutTargetGuard p j).trans (decide_eq_true hj)⟩

theorem cutTargetSearchEq (p : Nat × Nat) :
    leastSearch (guard (cutTargetCode p)) (cutTargetGuardExists p) = cutProofCode p.1 p.2 := by
  have h : guard (cutTargetCode p) = fun j => decide (Accepts (p.1+2) (paddedActual p.1 p.2) j) :=
    funext (cutTargetGuard p)
  unfold cutProofCode
  congr

theorem cutProofCodeComputable (h : Computable cutTargetCode) :
    Computable (fun p : Nat × Nat => cutProofCode p.1 p.2) :=
  (searchForTargetComputable cutTargetCode h cutTargetGuardExists).of_eq cutTargetSearchEq

#print axioms guardExact
#print axioms guardPrim
#print axioms cutProofCodeComputable
end NativeLongAsk.OrderSemantic.OpenAggregate
