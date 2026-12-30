import StockModelOriginalCompiler
import StockModelStaticDispatch
import StockModelCutSource

/-! The actual compiled all-29 table chooses and wraps its own tag-8
Cut task; this is not an alternate interpreter for the authored source. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelOriginalCutSelect
open Bridge Code
open StockSponsor.Static.Rules
open StockModelOriginalCompiler (network)
open StockModelCutSource (cutWord)
open StockModelStaticDispatch (label chosen_entry chosen_call chosen_return)
open StockWordFields (field_model nth)
variable {M : Type} [Ops M] [Model M]

def cutTable := [caseId.box,caseBotL.box,caseWkL.box,caseWkR.box,
   caseCtrL.box,caseCtrR.box,caseUnfocusL.box,caseUnfocusR.box,
   caseCut.box,caseNegL.box,caseNegR.box,caseImpL.box,
   caseImpR.box,caseAndL1.box,caseAndL2.box,caseAndR.box,
   caseOrL.box,caseOrR1.box,caseOrR2.box,caseAllL.box,
   caseAllR.box,caseExR.box,caseExL.box,caseProvider.box,
   caseProvider.box,caseProvider.box,caseProvider.box,caseProvider.box,caseProvider.box]

theorem actual_table : table = StockSponsor.Static.dispatch opcode cutTable := rfl

def key (A L R ctx roof : M) : M := pairN (cutWord A L R) (pairN ctx roof)

theorem opcode_cut (A L R ctx roof : M) :
    at1 opcode (key A L R ctx roof) = lit 8 := by
  let v := push (key A L R ctx roof) Fin.elim0
  have v0 : v 0 = key A L R ctx roof := rfl
  change eval (StockIndexedUnifiedPRArithmetic.field (one first (.proj 0)) 0) v = _
  rw [field_model,oneE,Equations.proj,v0,fE,key,fstPair]
  change head (cutWord A L R) = _
  exact headCons _ _

theorem entry (A L R ctx roof : M) :
    at1 network.entry (key A L R ctx roof) =
      label 8 (at1 caseCut.box.entry (key A L R ctx roof)) :=
  chosen_entry cutTable 8 opcode caseCut.box _ (opcode_cut _ _ _ _ _) rfl

theorem call (pc v child save : M)
    (t : at1 caseCut.box.turn (pairN pc v) = pairN (S child) save) :
    at1 network.turn (pairN (label 8 pc) v) = pairN (S child) (label 8 save) :=
  chosen_call cutTable 8 opcode caseCut.box _ _ _ _ rfl t

theorem returned (pc v answer : M)
    (t : at1 caseCut.box.turn (pairN pc v) = pairN Z answer) :
    at1 network.turn (pairN (label 8 pc) v) = pairN Z answer :=
  chosen_return cutTable 8 opcode caseCut.box _ _ _ rfl t

#print axioms entry
#print axioms call
#print axioms returned
end Aperture.PRA.StockModelOriginalCutSelect
