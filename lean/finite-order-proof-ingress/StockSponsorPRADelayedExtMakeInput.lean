import StockSponsorPRAFromTree

/-! Source-only: directly disassemble the existing make1 entry. Retained
scope and target are exact projections; the element sort is field 1 of
the original raw Pf word. No new provider or caller-authored target. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static.ExtMakeInput
open Aperture.PRA
open StockSponsor.PRA
open StockTheoryLeafEnvelope (Request Rule)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectNode)
open Z3Source (SortTy)

abbrev Domain := Request × SortTy
def key (x : Domain) := code (x.1,Rule.ext x.2)
def packet : Rep key (fun x => (x.1,Rule.ext x.2)) := Rep.ofInput _
def request : Rep key (fun x => x.1) := packet.first
def elem : Rep key (fun x => x.2) :=
  Rep.extract packet.second.out 1 (fun x => x.2)
    (by intro x; change inspectWord (ruleCode (Rule.ext x.2)) 1 = _
        rw [ruleCode,inspectNode]; rfl)

theorem realProvider :
    Provider.make1.out.pr =
      (Rep.Provider_ext request.Scope_trace elem request.Request_target).out.pr := rfl

variable {M : Type} [Ops M] [Model M]

private theorem packetRun (z : M) : at1 packet.out.pr z = z := by
  unfold packet
  exact Rep_ofInput_M _ _

private theorem requestRun (z : M) : at1 request.out.pr z = F z := by
  change at1 packet.first.out.pr z = F z
  rw [Rep_first_M packet,packetRun]

private theorem fieldsRun (z : M) : at1 request.requestFields.out.pr z = F z :=
  requestRun z

theorem modelScope (req pf : M) :
    at1 request.Scope_trace.out.pr (pairN req pf) = F req := by
  change at1 request.requestFields.first.out.pr (pairN req pf) = F req
  rw [Rep_first_M request.requestFields,fieldsRun,fstPair]

theorem modelElem (req pf : M) :
    at1 elem.out.pr (pairN req pf) = fieldM pf 1 := by
  unfold elem
  rw [Rep_extract_M,Rep_second_M packet,packetRun,sndPair]

theorem modelTarget (req pf : M) :
    at1 request.Request_target.out.pr (pairN req pf) = G (G req) := by
  change at1 request.requestFields.second.second.out.pr (pairN req pf) = G (G req)
  rw [Rep_second_M request.requestFields.second,Rep_second_M request.requestFields,fieldsRun,fstPair]

#print axioms realProvider
#print axioms modelScope
#print axioms modelElem
#print axioms modelTarget
end StockSponsor.Static.ExtMakeInput
