import StockSponsorPRADelayedDiagGenerated
/-!
**Search terms** · Zω | object PRA | extensionality | historical make1 | diagonal | retained provider
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed
open Aperture.PRA
open Aperture.PRA.Object (Derives plain)
open Static.Provider (make0 make1 make2)
open Static.Occurrence (target)
open Static.ExtMakeInput (realProvider modelElem modelTarget)
open Numeric (render_forall)
open Paths.Diag (rendered make_eval generated_ok)

theorem extensionality {M : Type} [Ops M] [Model M] :
    TreeSound (M:=M) 24 make1.out.pr := by
  intro p c b a
  obtain ⟨parse,tag,live,_,_⟩ := a
  obtain ⟨P,h⟩ := Paths.digits (M:=M)
  obtain ⟨R,k⟩ := Paths.paths h
  have owns := (ExtRoof.originalPort p c b parse tag live).2.2
  let D := at1 target.out.pr (pairN p (pairN c b))
  change memM (sNegM (render (ExtRoof.selectedFormula p c) b)) D = O at owns
  rw [ExtFormulaSource.originalSelected p c parse tag,render_forall,render_forall,rendered] at owns
  rw [requestAt,realProvider,make_eval,modelElem,modelTarget,reqM,sndPair,sndPair]
  exact generated_ok k (Paths.Jobs.checked k) _ _ owns

structure Two (M : Type) [Ops M] [Model M] : Prop where
  comp : TreeSound (M:=M) 23 make0.out.pr
  ind : TreeSound (M:=M) 25 make2.out.pr

theorem afterExtensionality (theory : ∀ (N : Type) [Ops N] [Model N], Two N) :
    Derives plain [] StockSponsor.PRA.Object.targetMatrix ∧
    Derives plain [] StockSponsor.PRA.Object.orderEmbedMatrix := by
  apply afterSubstitution
  intro N _ _
  obtain ⟨c,i⟩ := theory N
  exact ⟨c,extensionality,i⟩

#print axioms extensionality
#print axioms afterExtensionality
end StockSponsor.PRA.Delayed
