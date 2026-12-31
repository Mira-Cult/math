import ParameterFreeReadersCoding.AnalyticTypedCompiler
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.FixedCutTheorem

namespace ParameterFreeReaders
open Aperture.Bridge Numeric
open Buchholz.ID.Candidates
open ObjectID.Named
open L2Logic.ACA0 (Certificate)

/-- The independently checked original Pi11-CA0 certificate refers to
the *same* conventional finite cut selected by the actual source proof
of this original reader. The assertion is about the finite cut's
literal comparator; no object proof of the original history-order
reduction is inferred from the host comparison. -/
theorem NamedCompilation.analyticCutPi11Certificate {t a} (c : NamedCompilation t a) (p : PR 3) :
    ∃ cert : Certificate, Certificate.check L2Logic.Pi11CA0.extraCheck cert
      (cutFormula (3+c.bank.length) (3+(c.analyticSource p).compileClosed.degree))=true :=
  finiteCutPi11Certificate _ _ (by omega)

theorem Typed.analyticCutPi11Certificate {t a} (h : Typed [] t a) (p : PR 3) :
    ∃ cert : Certificate, Certificate.check L2Logic.Pi11CA0.extraCheck cert
      (cutFormula (3+h.analyticCompilation.bank.length) (3+(h.analyticSource p).compileClosed.degree))=true :=
  h.analyticCompilation.analyticCutPi11Certificate p

theorem LevelTyped.analyticCutPi11Certificate {m t a} (h : LevelTyped m [] t a) (p : PR 3) :
    ∃ cert : Certificate, Certificate.check L2Logic.Pi11CA0.extraCheck cert
      (cutFormula (3+h.analyticCompilation.val.bank.length) (3+(h.analyticSource p).compileClosed.degree))=true :=
  h.analyticCompilation.val.analyticCutPi11Certificate p

#print axioms NamedCompilation.analyticCutPi11Certificate
#print axioms LevelTyped.analyticCutPi11Certificate
end ParameterFreeReaders
