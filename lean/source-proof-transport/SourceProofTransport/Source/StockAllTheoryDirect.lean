import SourceProofTransport.Source.StockTheoryNatCovKits
import SourceProofTransport.Source.StockBucketTheoryKits
import SourceProofTransport.Source.StockNatEqSubstGeneric
import SourceProofTransport.Source.StockCompCanonicalDirect

/-! Optional unrun composed policy. It selects direct candidate material
for every theory family; a failed recognized candidate stays a refusal.
No fallback to a semantic exporter. The same source Kit is supplied to
the independent installed-tree auditor. -/
namespace StockAllTheoryDirect
open Z3Source
open StockTheoryLeafEnvelope (Kit)

def knownTheory : Kit := fun r =>
  match r.rule with
  | .comp _ _ => StockCompCanonicalDirect.kit r
  | .ext _ => StockBucketTheoryKits.kit r
  | .eqSubst .nat _ _ _ => StockNatEqSubstGeneric.kit r
  | .eqSubst (.set _) _ _ _ => StockBucketTheoryKits.kit r
  | .ind _ | .eqRefl _ _ | .pa _ => StockTheoryNatCovKits.knownTheory r

end StockAllTheoryDirect
