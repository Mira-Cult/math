import PAAnalysis.ProofTheory.Bounding

import PAAnalysis.OrdinalCoding
import PAAnalysis.OrdinalCutoffs
import PAAnalysis.SigmaReceipt.SigmaReceiptComplete

/-! Canonical PA ordinal-analysis leaf. The underlying proof terms are
the former BeeperPA proof-theory development, now using the one
shared PALogic source calculus. Legacy declaration namespaces are
retained for clients; this façade imports no machine-specific code. -/
namespace PAAnalysis
export BeeperPA.Ordinal (RawE0 E0)
export BeeperPA.CutElim (Sigma1Form InfForm InfProof cut_elim embed_pa pa_to_cutFree
  pa_derives_pi02_bounded pa_sound)
end PAAnalysis

#print axioms PAAnalysis.pa_derives_pi02_bounded
#print axioms PAAnalysis.pa_to_cutFree
#print axioms PAAnalysis.cut_elim
