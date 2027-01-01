import ArithmeticCalculus.LiteralCutObstruction
import GuardedSequent.Certificate.Printer
import GuardedSequent.Stock.StockExport
/-! The exact same Stock theorem does have a cut-free certificate in
the guarded calculus, whose analytic arithmetic lines are richer. -/
set_option autoImplicit false
namespace Z3Source.LiteralCutObstruction
open RichGentzen RichGentzen.Signed

def actualGuardedCertificate : Tree :=
  RichGentzen.Stock.normalize (by decide : 1 < Ctx.z2.length) accepted

theorem actualGuardedAudit :
    actualGuardedCertificate.audit 2 (translate Ctx.z2 ⟨[],[atom]⟩) = true :=
  RichGentzen.Stock.accepted (by decide : 1 < Ctx.z2.length) accepted

theorem guardedCertificate :
    ∃ t : Tree, t.audit 2 (translate Ctx.z2 ⟨[],[atom]⟩) = true :=
  ⟨actualGuardedCertificate,actualGuardedAudit⟩

theorem exactContrast :
    (∃ p, infer Ctx.z2 p = some ⟨[],[atom]⟩) ∧
    (¬ ∃ p, infer Ctx.z2 p = some ⟨[],[atom]⟩ ∧ cutFree p = true) ∧
    (∃ t : Tree, t.audit 2 (translate Ctx.z2 ⟨[],[atom]⟩) = true) := by
  exact ⟨⟨acceptedProof,accepted⟩,
    fun ⟨p,h,cf⟩ => by rw [noCutFreeProof p h] at cf; contradiction,
    guardedCertificate⟩

#print axioms actualGuardedCertificate
#print axioms actualGuardedAudit
#print axioms guardedCertificate
#print axioms exactContrast
end Z3Source.LiteralCutObstruction
