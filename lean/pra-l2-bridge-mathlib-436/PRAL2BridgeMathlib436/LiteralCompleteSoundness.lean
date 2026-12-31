import PRAL2BridgeMathlib436.LiteralInductionRow
import PRAL2BridgeMathlib436.LiteralDistributionRows
import PRAL2BridgeMathlib436.LiteralComprehensionRow
import PRAL2BridgeMathlib436.LiteralSoundnessInduction
import PRAL2BridgeMathlib436.LiteralCertificateSoundness

/-! Full literal internal soundness for the original ACA₀ raw checker
with one fixed extra sentence, whose truth is the only extra premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem ModelClauses.weaken' {R S : Nat} (h:ModelClauses T Γ R S) {Δ : List L2.Form}
    (ext:∀ f∈Γ,f∈Δ) : ModelClauses T Δ R S :=
  ⟨weaken h.eq ext,weaken h.lt ext,weaken h.mem ext,weaken h.imp ext,weaken h.neg ext,
    weaken h.all0 ext,weaken h.all1 ext,weaken h.comprehension ext⟩

theorem axiomTruthAll {R S : Nat} (h:ModelClauses T Γ R S) : AxiomTruth T Γ S := by
  intro Δ ext e n a b c ok dc
  apply axCaseSplit (args2 e n) ok
  intro i hi
  let E:=Δ++[graph (axTag i) (args2 e n) (.num 1)]
  have EE:∀ f∈Δ,f∈E:=fun f hf=>List.mem_append_left _ hf
  have ef:∀ f∈Γ,f∈E:=fun f hf=>EE _ (ext _ hf)
  have hi' : i<21:=hi
  have iTag:D T E (graph (axTag i) (args2 e n) (.num 1)):=hyp (List.mem_append_right _ (List.mem_singleton_self _))
  have ok':D T E (graph axChecked (args2 e n) (.num 1)):=weaken ok EE
  have dc':D T E (graph bodyConclusion (args2 e n) c):=weaken dc EE
  have all:=ModelClauses.weaken' h ef
  let rules:=instanceRules all
  have cases:i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7∨i=8∨i=9∨i=10∨i=11∨i=12∨i=13∨i=14∨i=15∨i=16∨i=17∨i=18∨i=19∨i=20:=by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowK1Truth rules e n a b c ok' iTag dc'
  · exact rowK2Truth rules e n a b c ok' iTag dc'
  · exact rowK3Truth rules e n a b c ok' iTag dc'
  · exact row3Truth rules e n a b c ok' iTag dc'
  · exact row4Truth rules e n a b c ok' iTag dc'
  · exact row5Truth rules e n a b c ok' iTag dc'
  · exact row6Truth rules e n a b c ok' iTag dc'
  · exact row7Truth rules e n a b c ok' iTag dc'
  · exact row8Truth rules e n a b c ok' iTag dc'
  · exact row9Truth rules e n a b c ok' iTag dc'
  · exact row10Truth rules e n a b c ok' iTag dc'
  · exact row11Truth rules e n a b c ok' iTag dc'
  · exact row12Truth rules e n a b c ok' iTag dc'
  · exact row13Truth rules e n a b c ok' iTag dc'
  · exact row14Truth rules e n a b c ok' iTag dc'
  · exact row15Truth rules e n a b c ok' iTag dc'
  · exact row16Truth rules e n a b c ok' iTag dc'
  · exact row17Truth rules e n a b c ok' iTag dc'
  · exact row18Truth rules e n a b c ok' iTag dc'
  · exact row19Truth rules e n a b c ok' iTag dc'
  · exact row20Truth all e n a b c ok' iTag dc'

theorem proofSound {R S : Nat} (h:ModelClauses T Γ R S) (e : Term) (extra:ExtraTruth T Γ S e) :
    D T Γ ((Relation.all (bodySound S bodyAccepted bodyConclusion)).compile (Fin.cases e Fin.elim0)) :=
  proofSoundFromAxioms (instanceRules h) (axiomTruthAll h) e extra

theorem certificateSound {R S : Nat} (h:ModelClauses T Γ R S) (e n q a b : Term) (extra:ExtraTruth T Γ S e)
    (ok:D T Γ (graph checkRawLiteral (terms3 e n q) (.num 1))) :
    D T Γ (satAt S q a b):=certificateSoundFromBody S e n q a b (proofSound h e extra) ok

#print axioms axiomTruthAll
#print axioms proofSound
#print axioms certificateSound
end L2Logic.CodedOmega.Literal.L2Transfer
