import OrdinalAnalysisExamples.ListingRecords
import Mathlib.Computability.RE

/-! Uniform program-index interpretation for certified orders.
Only accepted certificates must have total test programs. Rejected
rows return a fixed zero without running their programs.
-/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Listing
open Nat.Partrec (Code)
open Nat.Partrec.Code

structure Interpreter where
  accept : Nat → Bool
  acceptPR : Primrec accept
  domainProgram : Nat → Code
  domainProgramPR : Primrec domainProgram
  comparisonProgram : Nat → Code
  comparisonProgramPR : Primrec comparisonProgram
  domainTotal : ∀ p, accept p=true → ∀ n, (eval (domainProgram p) n).Dom
  comparisonTotal : ∀ p, accept p=true → ∀ n, (eval (comparisonProgram p) n).Dom

def guardedEval (I : Interpreter) (program : Nat → Code) (p n : Nat) : Part Nat :=
  bif I.accept p then eval (program p) n else Part.some 0

theorem guardedEvalPR (I : Interpreter) (program : Nat → Code) (pr : Primrec program) :
    Partrec₂ (guardedEval I program) := by
  unfold Partrec₂ guardedEval
  exact Partrec.cond (I.acceptPR.to_comp.comp Computable.fst)
    (eval_part.comp (pr.to_comp.comp Computable.fst) Computable.snd) ((Computable.const (0:Nat) : Computable (fun _ : Nat × Nat => 0)).partrec)

theorem guardedTotal (I : Interpreter) (program : Nat → Code)
    (total : ∀ p, I.accept p=true → ∀ n, (eval (program p) n).Dom) (p n : Nat) :
    (guardedEval I program p n).Dom := by
  unfold guardedEval
  cases b : I.accept p
  · trivial
  · exact total p b n

noncomputable def actualValue (I : Interpreter) (program : Nat → Code)
    (total : ∀ p, I.accept p=true → ∀ n, (eval (program p) n).Dom) (p n : Nat) : Nat :=
  (guardedEval I program p n).get (guardedTotal I program total p n)

theorem actualValueComputable (I : Interpreter) (program : Nat → Code) (pr : Primrec program)
    (total : ∀ p, I.accept p=true → ∀ n, (eval (program p) n).Dom) :
    Computable₂ (actualValue I program total) := by
  apply Partrec.of_eq_tot (guardedEvalPR I program pr)
  intro ⟨p,n⟩
  exact ⟨guardedTotal I program total p n,rfl⟩

noncomputable def Interpreter.certificates (I : Interpreter) : Certificates where
  accepted := I.accept
  legal p n := actualValue I I.domainProgram I.domainTotal p n == 1
  prior p m n := actualValue I I.comparisonProgram I.comparisonTotal p (Nat.pair m n) == 1

theorem legalComputable (I : Interpreter) : Computable₂ I.certificates.legal :=
  Primrec.beq.comp Primrec.id (Primrec.const 1) |>.to_comp.comp
    (actualValueComputable I I.domainProgram I.domainProgramPR I.domainTotal)

theorem priorComputable (I : Interpreter) :
    Computable (fun t : Nat × Nat × Nat => I.certificates.prior t.1 t.2.1 t.2.2) := by
  unfold Interpreter.certificates
  exact (Primrec.beq.comp Primrec.id (Primrec.const 1)).to_comp.comp
    ((actualValueComputable I I.comparisonProgram I.comparisonProgramPR I.comparisonTotal).comp Computable.fst
      (Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)))

theorem uniformComputable (T : Certificates)
    (lc : Computable₂ T.legal)
    (pc₀ : Computable (fun t : Nat × Nat × Nat => T.prior t.1 t.2.1 t.2.2)) :
    Computable (uniformTest T) := by
  let p : Nat → Nat := fun n => (Nat.unpair n).1
  let i : Nat → Nat := fun n => (Nat.unpair n).2
  let half : Nat → Nat := fun n => i n/2
  let parsed : Nat → Nat × Nat := fun n => Nat.unpair (half n)
  have pc : Computable p := Primrec.fst.to_comp.comp Primrec.unpair.to_comp
  have ic : Computable i := Primrec.snd.to_comp.comp Primrec.unpair.to_comp
  have hc : Computable half := (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).to_comp.comp ic
  have parsec : Computable parsed := Primrec.unpair.to_comp.comp hc
  have legalc : Computable (fun n => T.legal (p n) (half n)) :=
    lc.comp pc hc
  have priorc : Computable (fun n => T.prior (p n) (parsed n).1 (parsed n).2) :=
    pc₀.comp (pc.pair parsec)
  have parityc : Computable (fun n => i n % 2 == 0) :=
    ((Primrec.beq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)).to_comp.comp ic)
  have l : Computable (fun n => bif T.legal (p n) (half n) then (1:Nat) else 0) :=
    Computable.cond legalc (Computable.const 1) (Computable.const 0)
  have r : Computable (fun n => bif T.prior (p n) (parsed n).1 (parsed n).2 then (1:Nat) else 0) :=
    Computable.cond priorc (Computable.const 1) (Computable.const 0)
  change Computable (fun n => bif i n % 2 == 0 then (bif T.legal (p n) (half n) then (1:Nat) else 0) else (bif T.prior (p n) (parsed n).1 (parsed n).2 then 1 else 0))
  exact Computable.cond parityc l r

theorem uniformInterpreter (I : Interpreter) : Computable (uniformTest I.certificates) :=
  uniformComputable I.certificates (legalComputable I) (priorComputable I)

theorem actualRecordsExist (I : Interpreter) : Nonempty (RecordSystem I.certificates) :=
  recordsExist I.certificates (uniformInterpreter I)

#print axioms uniformInterpreter
#print axioms actualRecordsExist
end OrdinalProperties.Listing
