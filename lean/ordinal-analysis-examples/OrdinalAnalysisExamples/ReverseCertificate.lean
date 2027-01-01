import OrdinalAnalysisExamples.FiberDescent
import ArithmeticCodingMathlib.BoundedPRCode

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Listing.Fiber
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Aperture Bridge Aperture.ComputabilityBridge
open Aperture.ComputabilityBridge.BoundedProgram
open OrdinalProperties.RecursivePresentation

def maxBound (f : Nat → Nat) (n : Nat) : Nat :=
  n.rec 0 fun i b => max (f i) b

theorem maxBoundPR {f : Nat → Nat} (h : Primrec f) : Primrec (maxBound f) :=
  Primrec.nat_rec₁ 0 (Primrec.nat_max.comp (h.comp Primrec.fst) Primrec.snd).to₂

theorem maxBoundLe (f : Nat → Nat) {i n : Nat} (h : i<n) : f i ≤ maxBound f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : i=n
    · subst i; exact Nat.le_max_left _ _
    · exact (ih (by omega)).trans (Nat.le_max_right _ _)

def reverseTest (n : Nat) : Nat :=
  if (Nat.unpair n).2 < (Nat.unpair n).1 then 1 else 0

theorem reverseTestPR : Primrec reverseTest := by
  unfold reverseTest
  apply Primrec.of_eq
    (Primrec.cond ((Primrec.nat_lt.comp (Primrec.snd.comp Primrec.unpair)
      (Primrec.fst.comp Primrec.unpair)).decide) (Primrec.const 1) (Primrec.const 0))
  intro n; by_cases h : (Nat.unpair n).2 < (Nat.unpair n).1 <;> simp [h]

structure ReversePrograms where
  dom : Code
  cmp : Code
  clock : Nat → Nat
  clockPR : Primrec clock
  domOK : ∀ i n, i<bound n → evaln (clock n) dom (i/2) = some 1
  cmpOK : ∀ i n, i<bound n → evaln (clock n) cmp (i/2) = some (reverseTest (i/2))

theorem reverseProgramsExist : Nonempty ReversePrograms := by
  obtain ⟨d,bd,dp,de⟩ := boundedCode ((Primrec.nat_iff).mp (Primrec.const (1:Nat)))
  obtain ⟨c,bc,cp,ce⟩ := boundedCode ((Primrec.nat_iff).mp reverseTestPR)
  let f := fun i => max (bd (i/2)) (bc (i/2))
  have fp : Primrec f :=
    Primrec.nat_max.comp (dp.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))
      (cp.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))
  refine ⟨⟨d,c,fun n => maxBound f (bound n),(maxBoundPR fp).comp boundPR,?_,?_⟩⟩
  · intro i n h
    exact liftBound (de _) ((Nat.le_max_left _ _).trans (maxBoundLe f h))
  · intro i n h
    exact liftBound (ce _) ((Nat.le_max_right _ _).trans (maxBoundLe f h))

theorem reverseFinished (R : ReversePrograms) (I : Interpreter) {p : Nat}
    (d : I.domainProgram p=R.dom) (c : I.comparisonProgram p=R.cmp) (n : Nat) :
    finished I p (bound n) (R.clock n)=true := by
  apply (finishedIff I p (bound n) (R.clock n)).mpr
  intro i hi
  unfold observed query
  split
  · simp [d,R.domOK i n hi]
  · simp [c,R.cmpOK i n hi]

theorem reverseLegal (R : ReversePrograms) (I : Interpreter) {p : Nat}
    (ok : I.accept p=true) (d : I.domainProgram p=R.dom) (n : Nat) :
    I.certificates.legal p n=true := by
  have hh := R.domOK (2*n) n (boundMembership n)
  rw [show 2*n/2=n by omega] at hh
  have hv : 1 ∈ guardedEval I I.domainProgram p n := by
    have := evaln_sound (k:=R.clock n) (show 1 ∈ evaln (R.clock n) R.dom n by simp [hh])
    simpa [guardedEval,ok,d] using this
  have e : actualValue I I.domainProgram I.domainTotal p n = 1 :=
    Part.mem_unique (Part.get_mem _) hv
  simp [Interpreter.certificates,e]

theorem reverseStep (R : ReversePrograms) (I : Interpreter) {p : Nat}
    (ok : I.accept p=true) (c : I.comparisonProgram p=R.cmp) (n : Nat) :
    I.certificates.prior p (n+1) n=true := by
  let i := 2*Nat.pair (n+1) n+1
  have hi : i < bound (n+1) := by
    simpa [i,Nat.max_eq_left (Nat.le_succ n)] using boundComparison (n+1) n
  have hh := R.cmpOK i (n+1) hi
  have e : i/2=Nat.pair (n+1) n := by dsimp [i]; omega
  rw [e] at hh
  simp [reverseTest] at hh
  have hv : 1 ∈ guardedEval I I.comparisonProgram p (Nat.pair (n+1) n) := by
    have := evaln_sound (k:=R.clock (n+1)) (show 1 ∈ evaln (R.clock (n+1)) R.cmp (Nat.pair (n+1) n) by simp [hh])
    simpa [guardedEval,ok,c] using this
  have ev : actualValue I I.comparisonProgram I.comparisonTotal p (Nat.pair (n+1) n)=1 :=
    Part.mem_unique (Part.get_mem _) hv
  simp [Interpreter.certificates,ev]

/-- For a fixed pair of genuinely PR reverse-order programs the local
proof-listing descent map requires only the syntactic acceptance/selection
facts of an ex-falso certificate transformer. This endpoint is a host
theorem with a literal PR2 witness, not an object PRA proof of those facts. -/
theorem reverseCertificateDescent (R : ReversePrograms) (I : Interpreter)
    (bad : Nat → Bool) (cert : Nat → Nat) (cp : Primrec cert)
    (accept : ∀ q, bad q=true → I.accept (cert q)=true)
    (domCode : ∀ q, bad q=true → I.domainProgram (cert q)=R.dom)
    (cmpCode : ∀ q, bad q=true → I.comparisonProgram (cert q)=R.cmp) :
    ∃ F : PR 2,
      (∀ q n, bad q=true → rawValid I (test F q n)=true) ∧
      (∀ q n, bad q=true → rawLess I (test F q (n+1)) (test F q n)=true) :=
  literalCertifiedDescendingMap I bad cert R.clock cp R.clockPR accept
    (fun q h => reverseLegal R I (accept q h) (domCode q h))
    (fun q h => reverseStep R I (accept q h) (cmpCode q h))
    (fun q h => reverseFinished R I (domCode q h) (cmpCode q h))

#print axioms reverseProgramsExist
#print axioms reverseCertificateDescent
end OrdinalProperties.Listing.Fiber

namespace OrdinalProperties.Listing.Fiber

theorem reverseFixedFiber (R : ReversePrograms) (I : Interpreter) (p : Nat)
    (domCode : I.domainProgram p=R.dom)
    (cmpCode : I.comparisonProgram p=R.cmp) :
    ∃ s : Nat → Nat, Primrec s ∧ ∀ n, valid I p (bound n) (s n)=true :=
  ⟨fun n => boundedStage I p (bound n) (R.clock n),
    (boundedStagePR I).comp ((Primrec.const p).pair boundPR |>.pair R.clockPR),
    fun n => boundedStageValid I (reverseFinished R I domCode cmpCode n)⟩

#print axioms reverseFixedFiber
end OrdinalProperties.Listing.Fiber
