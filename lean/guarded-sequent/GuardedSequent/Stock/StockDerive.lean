import GuardedSequent.Stock.StockValid
import GuardedSequent.Automation.SourceDerivationPlan

/-! Executable interpretation into the original stock proof data. -/
namespace RichGentzen.Stock
open Z3Source
open Z3Source.OpenWf

declare_guarded_source_derivation data derive

#print axioms derive
end RichGentzen.Stock
