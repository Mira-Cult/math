import LeanToCalculus.Representation
import LeanToPRA
import LeanToStock.PRAReadback
import LeanToStock.ScopedReadback
import ArithmeticCalculusL2.ACAStatement
set_option autoImplicit false
namespace LeanToStock
open Aperture.PRA.Object
open ArithmeticCalculusL2.Scoped ArithmeticCalculusL2.Named
open L2Logic.ACA0.Context PALogic.Spec.PA
open LeanToCalculus

/-- Exact open arithmetic Stock profile. The one real parameter is unused
in the translated arithmetic formula; the original gate still checks it. -/
structure StockGoal where
  arity : Nat
  formula : F arity 1

def StockGoal.derives (g : StockGoal) : Prop :=
  Nonempty (ArithmeticCalculusL2.Typed [] g.formula)

def StockGoal.meaning (g : StockGoal) : Prop :=
  ∀ (ν : Fin g.arity→Nat) (s : Fin 1→Nat→Prop),scopedMeaning ν s g.formula

def sourceCalculus : Calculus where
  Judgment := Fm
  derives p := Derives plain [] p
  meaning p := ∀ ν : Nat→Nat,p.holds ν

def stockCalculus : Calculus where
  Judgment := StockGoal
  derives := StockGoal.derives
  meaning := StockGoal.meaning

def canonicalEnv (n : Nat) (i : Nat) : N n :=
  if h:i<n then .atN ⟨i,h⟩ else .zero

def stockGoal (p : Fm) : StockGoal :=
  ⟨p.bound,formula (canonicalEnv p.bound) (fun _=>0) (translate Term.var p)⟩

theorem stockGoalDerives (p : Fm) (d : Derives plain [] p) :
    (stockGoal p).derives :=
  ArithmeticCalculusL2.Named.aca0
    (praLiteralTheorem (T:=fun _=>False) d) (canonicalEnv p.bound) (fun _=>0)

theorem stockGoalMeaning (p : Fm) :
    (∀ ν : Nat→Nat,p.holds ν) ↔ (stockGoal p).meaning := by
  constructor
  · intro h ν s
    exact (scopedNamedMeaning _ _ _ ν s).mpr
      ((translatedMeaning p Term.var _ _).mpr (h _))
  · intro h ν
    let a : Fin p.bound→Nat := fun i=>ν i.val
    have hs:=h a (fun _ _=>False)
    have named := (scopedNamedMeaning _ _ _ a (fun _ _=>False)).mp hs
    have raw := (translatedMeaning p Term.var _ _).mp named
    apply (Fm.holdsAgree _ _ p ?_).mpr raw
    intro i hi
    simp [canonicalEnv,hi,numValue,Term.eval,a]

/-- Actual generic verified compiler fallback. Neither proof transport nor
meaning is obtained from a strength comparison. -/
def praToStock : ProofTransport sourceCalculus stockCalculus where
  judgment:=stockGoal
  sound:=stockGoalDerives
  exactMeaning:=stockGoalMeaning

structure StockCompiled where
  goal : StockGoal
  proofExists : goal.derives

def uptranslate (p : LeanToPRA.Compiled) : StockCompiled :=
  ⟨stockGoal p.formula,stockGoalDerives p.formula p.derivation⟩

/-- Exact original Stock checker and arithmetic gate, not a substitute
calculus. Nonempty reflects the existing proof-existence API. -/
theorem actualChecker (p : StockCompiled) :
    ∃ pf : Z3Source.Pf,
      Z3Source.infer [p.goal.arity,1] pf=
        some ⟨[],[p.goal.formula.raw]⟩ ∧ ArithmeticCalculusL2.Scoped.Aca.ACA pf := by
  obtain ⟨q⟩:=p.proofExists
  exact ⟨q.proof,q.checked,q.arithmetic⟩

#print axioms stockGoalDerives
#print axioms stockGoalMeaning
#print axioms actualChecker
end LeanToStock

namespace LeanToStock
open Aperture.PRA.Object Aperture.PRA.Object.Certificates
open Aperture.PRA.Object.Certificates.Compact

def fromCertificate {p : Fm} (c : CheckedPacked ⟨[],p⟩) : StockCompiled :=
  ⟨stockGoal p,stockGoalDerives p c.derives⟩

theorem fromCertificateGoal {p : Fm} (c : CheckedPacked ⟨[],p⟩) :
    (fromCertificate c).goal=stockGoal p := rfl

end LeanToStock
