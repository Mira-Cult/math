import ArithmeticCodingMathlib.RecursiveReceiptSound
import ArithmeticCodingMathlib.RecursiveReceiptComplete
import ArithmeticCodingMathlib.LiteralRecursiveMachine
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Aperture.ComputabilityBridge.RecursiveReceipt
open Aperture.Bridge Aperture.Code Nat.Partrec.Code Denumerable Encodable
open Aperture.ComputabilityBridge (literalCompile compileEval evalComp evalPair leftEval rightEval)

def checkReceiptPR : PR 2 :=
  eqIf (one evalValidPR (.proj 0)) (constant 1)
    (eqIf (squarePairE (one (cOf root) (.proj 0)) (one (nOf root) (.proj 0))) (.proj 1) (constant 1) .zero)
    .zero

theorem checkReceiptExact (r q : Nat) :
    test checkReceiptPR r q=1 ↔ unary evalValidPR r=1 ∧ Nat.pair (codeH r) (inputH r)=q := by
  unfold checkReceiptPR test
  rw [runEq,runOne,runConstant]
  change (if unary evalValidPR r=1 then _ else _)=1 ↔ _
  split
  next h=>
    rw [runEq,squarePairEExact,runOne,runOne,runConstant]
    change (if Nat.pair (codeH r) (inputH r)=q then 1 else 0)=1 ↔ _
    simp [h]
  next h=>simp [h,PR.eval]

def inverseGuardPR : PR 2 := eqIf checkReceiptPR (constant 1) .zero (constant 1)
theorem inverseGuardExact (r q : Nat) :
    test inverseGuardPR r q=if test checkReceiptPR r q=1 then 0 else 1 := by
  unfold inverseGuardPR test
  rw [runEq,runConstant]
  rfl

/-- The input to the minimizer's guard is a Mathlib pair (q,r).
The literal PR checker expects right-associated arguments (r,q). -/
def searchGuardMachine : Machine :=
  .comp (literalCompile inverseGuardPR) (.pair .right (.pair .left .zero))

theorem searchGuardMachineExact (q r : Nat) :
    searchGuardMachine.eval (Nat.pair q r)=Part.some (if test checkReceiptPR r q=1 then 0 else 1) := by
  unfold searchGuardMachine
  apply evalComp (evalPair (rightEval q r) (evalPair (leftEval q r) rfl))
  rw [←inverseGuardExact]
  exact compileEval inverseGuardPR (cons r (cons q Fin.elim0))

def receiptOraclePred (q r : Nat) : Bool := test checkReceiptPR r q==1

def searchReceiptMachine : Machine :=
  .comp (.rfind' searchGuardMachine) (.pair .id .zero)

/-- The machine is literally minimization of the finite numerical
receipt checker; neither target evaluation nor the bounded interpreter
occurs in the program. -/
theorem searchReceiptMachineExact (q : Nat) :
    searchReceiptMachine.eval q=Nat.rfind (fun r=>Part.some (receiptOraclePred q r)) := by
  change ((Nat.Partrec.Code.pair .id .zero).eval q).bind (Nat.Partrec.Code.rfind' searchGuardMachine).eval=_
  rw [evalPair (eval_id q) rfl,Part.bind_some,findEval]
  have e : findPred searchGuardMachine q 0=(fun r=>Part.some (receiptOraclePred q r)) := by
    funext n
    unfold findPred receiptOraclePred
    rw [Nat.add_zero,searchGuardMachineExact,Part.map_some]
    by_cases h : test checkReceiptPR n q=1 <;> simp [h]
  rw [e]
  exact Part.map_id' (fun _=>Nat.add_zero _) _

def receiptOutputMachine : Machine :=
  .comp (literalCompile (vOf root)) (.pair .id .zero)

theorem receiptOutputMachineExact (r : Nat) : receiptOutputMachine.eval r=Part.some (valueH r) :=
  evalComp (evalPair (eval_id r) rfl) (compileEval (vOf root) (cons r Fin.elim0))

/-- Explicit independent universal code, made solely from ordinary
partial-recursive code constructors and a literal finite receipt
checker. Its input is the actual numerical code and argument. -/
def explicitUniversalMachine : Machine :=
  .comp receiptOutputMachine searchReceiptMachine

theorem explicitUniversalMachineExact (w n : Nat) :
    explicitUniversalMachine.eval (Nat.pair w n)=(ofNat Machine w).eval n := by
  apply Part.ext
  intro v
  constructor
  · intro h
    change v∈(searchReceiptMachine.eval (Nat.pair w n)).bind receiptOutputMachine.eval at h
    obtain ⟨r,hr,hv⟩ := Part.mem_bind_iff.mp h
    rw [receiptOutputMachineExact] at hv
    have eq : v=valueH r := Part.mem_some_iff.mp hv
    rw [searchReceiptMachineExact] at hr
    have hvalid : test checkReceiptPR r (Nat.pair w n)=1 := by
      have h' := Nat.rfind_spec hr
      simpa [receiptOraclePred] using h'
    obtain ⟨hg,hp⟩ := (checkReceiptExact _ _).mp hvalid
    have hpair := Nat.pair_eq_pair.mp hp
    have he := evalReceiptSound r hg
    rw [hpair.1,hpair.2] at he
    exact eq.symm ▸ he
  · intro h
    obtain ⟨r,hr⟩ := hasReceiptEval h
    have hvalid : test checkReceiptPR r (Nat.pair w n)=1 := (checkReceiptExact _ _).mpr
      ⟨hr.valid,by rw [hr.code,hr.input];simp⟩
    obtain ⟨q,hq,_⟩ := Nat.rfind_min' (p:=receiptOraclePred (Nat.pair w n)) (m:=r) (by simp [receiptOraclePred,hvalid])
    have hq' : test checkReceiptPR q (Nat.pair w n)=1 := by
      have e := Nat.rfind_spec hq
      simpa [receiptOraclePred] using e
    obtain ⟨hg,hp⟩ := (checkReceiptExact _ _).mp hq'
    have hpair := Nat.pair_eq_pair.mp hp
    have he := evalReceiptSound q hg
    rw [hpair.1,hpair.2] at he
    have e : valueH q=v := Part.mem_unique he h
    change v∈(searchReceiptMachine.eval (Nat.pair w n)).bind receiptOutputMachine.eval
    rw [searchReceiptMachineExact]
    apply Part.mem_bind hq
    rw [receiptOutputMachineExact,e]
    exact Part.mem_some _

#print axioms explicitUniversalMachineExact
end Aperture.ComputabilityBridge.RecursiveReceipt
