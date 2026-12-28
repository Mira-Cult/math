import ArithmeticCalculus.Admission
import GuardedSequent.Stock.StockExport

/-! Thin checked-source adapter to the original guarded compiler and
cut-free target normalizer. The exact original proof and sequent
are supplied by ArithmeticCalculus, not reconstructed by this layer. -/
namespace GuardedSequent.Source

def compile {ctx : ArithmeticCalculus.Ctx} (hk : 1 < ctx.length)
    (a : ArithmeticCalculus.Admission ctx) : RichGentzen.Internal.CutTree :=
  RichGentzen.Stock.compile hk a.checked

def normalize {ctx : ArithmeticCalculus.Ctx} (hk : 1 < ctx.length)
    (a : ArithmeticCalculus.Admission ctx) : RichGentzen.Tree :=
  RichGentzen.Stock.normalize hk a.checked

theorem compileAudit {ctx : ArithmeticCalculus.Ctx} (hk : 1 < ctx.length)
    (a : ArithmeticCalculus.Admission ctx) :
    (compile hk a).audit ctx.length (RichGentzen.translate ctx a.conclusion) = true :=
  RichGentzen.Stock.checked hk a.checked

theorem normalizedAudit {ctx : ArithmeticCalculus.Ctx} (hk : 1 < ctx.length)
    (a : ArithmeticCalculus.Admission ctx) :
    (normalize hk a).audit ctx.length (RichGentzen.translate ctx a.conclusion) = true :=
  RichGentzen.Stock.accepted hk a.checked

theorem paired {ctx : ArithmeticCalculus.Ctx} (hk : 1 < ctx.length)
    (a : ArithmeticCalculus.Admission ctx) :
    RichGentzen.pairCheck ctx a.proof (normalize hk a) = true := by
  unfold RichGentzen.pairCheck
  have checked : Z3Source.infer ctx a.proof = some a.conclusion := a.checked
  rw [checked]
  exact normalizedAudit hk a

theorem agreesRun {ctx : ArithmeticCalculus.Ctx} (hk : 1 < ctx.length)
    (a : ArithmeticCalculus.Admission ctx) :
    RichGentzen.Stock.run ctx a.proof = some (normalize hk a) := by
  unfold RichGentzen.Stock.run
  rw [dite_eq_left hk]
  split
  · rename_i e
    have checked : Z3Source.infer ctx a.proof = some a.conclusion := a.checked
    rw [e] at checked
    contradiction
  · rename_i q e
    have eq : q = a.conclusion := Option.some.inj (e.symm.trans a.checked)
    subst q
    rfl

end GuardedSequent.Source
