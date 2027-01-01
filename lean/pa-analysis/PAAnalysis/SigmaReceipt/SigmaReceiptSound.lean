import PAAnalysis.SigmaReceipt.SigmaReceiptConnectives
import PAAnalysis.SigmaReceipt.SigmaReceiptUniversal
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open Aperture.Code Aperture.Bridge Aperture.Batch Aperture.KB
open Aperture.Code.BoundedReceiptGuard SigmaWitness BeeperPA.CutElim PALogic.PATrace

theorem sound (r : Nat) (h : unary checkPR r=1) : Good r := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    have loc := (checkLocal r).mp h
    rw [guard,holds] at loc
    have q := loc.2
    change (either _).holds _ I r at q
    simp only [either,holds,false_or,or_false] at q
    rcases q with q|q|q|q|q|q|q|q
    · exact atomicSound 0 r false false q
    · exact atomicSound 1 r true false q
    · exact atomicSound 2 r false true q
    · exact atomicSound 3 r true true q
    · exact binarySound 4 r false ih q
    · exact binarySound 5 r true ih q
    · exact existentialSound r ih q
    · exact universalSound r ih q

theorem verifySound (f e r : Nat) (h : test3 verifyPR f e r=1) :
    ∃ q : Form, encodeFormula q=f ∧ Sigma1Form q ∧ q.holds (termEnv (unpack e)) := by
  obtain ⟨⟨q,hq⟩,hm,hf,he,ok⟩ := (verifyExact f e r).mp h
  obtain ⟨b,hb,tb⟩ := sound r ok
  simp only [modeEval,formEval,envEval,runI] at hm hf he
  have eq : b.form=q := formCodeInj (hb.trans (hf.trans (by rw [←hq,encodeFormula,decoded])))
  exact ⟨q,hq,eq ▸ b.sigma,eq ▸ (he ▸ tb hm)⟩

#print axioms sound
#print axioms verifySound
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt
