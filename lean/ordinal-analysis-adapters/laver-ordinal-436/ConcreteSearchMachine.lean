import ArithmeticCodingMathlib.LiteralRecursiveMachine
import RecursiveCertificateSearch

/-! Materialized code, not merely an existential machine realization. -/
namespace NativeQuery.RecursiveCertificateSearch
open Aperture Aperture.Bridge Aperture.Code Aperture.Batch
open Aperture.ComputabilityBridge
open Nat.Partrec.Code
open OrdinalAnalysis
open NativeCertificateSearch
open Z3Source
open Aperture.Graded.PrimitiveDescent.Walk (sequent)

attribute [local irreducible] candidatePR
def testProgram : PR 2 :=
  eqIf (one candidatePR (pair (.proj 0) (.proj 1))) (constant 1) .zero (constant 1)

theorem testProgramEq (g j : Nat) :
    test testProgram g j=if check g j then 0 else 1 := by
  unfold testProgram check test
  rw [runEq,runOne,runPair]
  change (if unary candidatePR (encode g j)=1 then 0 else 1)=_
  by_cases h : unary candidatePR (encode g j)=1 <;> simp [h]

attribute [local irreducible] testProgram
def testMachine : Machine :=
  .comp (literalCompile testProgram) (.pair .left (.pair .right .zero))

theorem testMachineEval (g j : Nat) :
    eval testMachine (Nat.pair g j)=Part.some (if check g j then 0 else 1) := by
  rw [←testProgramEq]
  exact evalComp (evalPair (leftEval _ _) (evalPair (rightEval _ _) rfl)) (compileEval testProgram (cons g (cons j Fin.elim0)))

attribute [local irreducible] testMachine
def actualSearchCode : Machine := .comp (.rfind' testMachine) (.pair Nat.Partrec.Code.id .zero)

theorem actualSearchEval (g : Nat) : eval actualSearchCode g=searchPartial g := by
  change eval (.pair Nat.Partrec.Code.id .zero) g >>= eval (.rfind' testMachine) = _
  rw [evalPair (eval_id _) (show eval .zero g=Part.some 0 by rfl)]
  change (Part.some (Nat.pair g 0)).bind (fun z : Nat=>eval (.rfind' testMachine) z)=_
  rw [Part.bind_some,eval,Nat.unpaired,Nat.unpair_pair]
  simp only [Nat.add_zero]
  let q : Nat → Part Bool := fun n => (fun m : Nat=> decide (m=0)) <$> eval testMachine (Nat.pair g n)
  change Part.map id (Nat.rfind q)=_
  rw [show Part.map id (Nat.rfind q)=Nat.rfind q from Part.map_id' (fun _=>rfl) _]
  unfold searchPartial
  congr 1
  funext n
  unfold q
  rw [testMachineEval,Part.map_eq_map,Part.map_some]
  cases check g n <;> simp

theorem actualMachineSearch (k : Nat) (p : PR 2)
    (h : ∃ f : Pf, infer (Ctx.empty k) f=some ⟨[],[WO (Aperture.Formula.formula p)]⟩) :
    ∃ j : Nat, machine.evaluates (Encodable.encode actualSearchCode)
      (encode k (sequent ⟨[],[WO (Aperture.Formula.formula p)]⟩)) j ∧
      (search k p h).proof=decodedProof j := by
  obtain ⟨j,hj⟩ := leastComplete k p h
  exact ⟨j,⟨actualSearchCode,by simp,by rw [actualSearchEval];exact hj⟩,exactSearchProof h hj⟩

#print axioms actualMachineSearch

#print axioms actualSearchEval
end NativeQuery.RecursiveCertificateSearch
