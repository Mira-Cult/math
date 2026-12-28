import OrdinalAnalysis.Compilation
import OrdinalAnalysis.Registry
import GuardedSequent
import GuardedSequent.SourceAdmission

set_option autoImplicit false
namespace OrdinalAnalysisAdapters436.Guarded
open OrdinalAnalysis
open RichGentzen

def stockCompiler :
    CheckedCompiler (Z3Source.Ctx × Z3Source.Pf) (fun _ => Tree)
      (fun i => 1 < i.1.length ∧ (Z3Source.infer i.1 i.2).isSome = true)
      (fun i t => pairCheck i.1 i.2 t = true) where
  compile i := Stock.run i.1 i.2
  exact i := by rw [Stock.succeeds,Bool.and_eq_true,decide_eq_true_eq]
  sound _ _ h := (Stock.correct h).2

def directCompiler (k : Nat) (C : Br) :
    CheckedCompiler Internal.CutTree (fun _ => Tree)
      (fun p => p.audit k C = true) (fun _ t => t.audit k C = true) where
  compile := Direct.compile k C
  exact p := by rw [Direct.succeeds]
  sound _ _ h := (Direct.correct h).2

/-- Exact typed admitted source in the input pair, retained unchanged
in the output together with the accepted cut-free guarded proof. -/
def admittedNormalization {ctx : ArithmeticCalculus.Ctx} (hk : 1 < ctx.length) :
    ProofTransformation (ArithmeticCalculus.Admission ctx)
      (ArithmeticCalculus.Admission ctx × Tree) (fun _ => True)
      (fun x => pairCheck ctx x.1.proof x.2 = true) where
  transform a := (a,GuardedSequent.Source.normalize hk a)
  sound a _ := GuardedSequent.Source.paired hk a

def stockEntry :=
  OrdinalAnalysis.Registry.entry
    ⟨"Finite-order arithmetic, original admitted context length >1",
     "Guarded signed cut-free target compiler"⟩ stockCompiler

def directEntry (k : Nat) (C : Br) :=
  OrdinalAnalysis.Registry.entry
    ⟨"Enriched guarded sequent calculus", "Direct audited cut normalization"⟩
    (directCompiler k C)

#print axioms stockEntry
#print axioms directEntry
#print axioms stockCompiler
#print axioms directCompiler
#print axioms admittedNormalization
end OrdinalAnalysisAdapters436.Guarded
