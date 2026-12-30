import StockSponsorPRAFromTree
import StockModelCompilerZero
import StockSponsorPRADelayedExtGrammar

/-! Source-only local q24 model price. Uses the genuine stock plan
compiler, actual fixed branch 24, the exact requested make1, and the
unchanged fromTree reserve word. No claim the raw provider passes check. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed.ExtPrice
open Aperture.PRA
open StockModelSourceGrammar (Parsed)
open StockModelOriginalCutSelect (cutTable)
open StockSponsor.Static.Rules (caseProvider)
open StockSponsor.Static.Provider (treePR leafPR make1)
open StockSponsor.Static.Occurrence (target)
variable {M : Type} [Ops M] [Model M]

theorem priceBranch (p c b : M) (tag : Aperture.PRA.head p = lit 24) :
    let w := pairN p (pairN c b)
    at1 StockSponsor.Static.planPR w = at1 leafPR w := by
  intro w
  obtain ⟨d,sel,got⟩ := StockModelCompilerZero.exact w 24
    (.inr (.inr ⟨by decide,by decide⟩))
    ((StockModelCompilerZero.opcode p c b).trans tag)
  have e : cutTable[24]? = some caseProvider.box := rfl
  rw [Option.some.inj (sel.symm.trans e)] at got
  rw [StockModelOriginalCompiler.exact]
  change G (StockModelCompilerChild.fetched w) = _
  rw [got,sndPair]
  rfl

theorem actualPrice (p c b : M) (parse : Parsed .proof p)
    (tag : Aperture.PRA.head p = lit 24) :
    let w := pairN p (pairN c b)
    let C := at1 target.out.pr w
    let req := reqM b c C
    at1 StockSponsor.Static.planPR w =
      planReserveM (fromTreeM (at1 make1.out.pr (pairN req p)) C) := by
  intro w C req
  have rawTag : fieldM p 0 = lit 24 := by
    obtain ⟨s,r,_⟩ := ExtGrammar.authoredPayload parse tag
    rw [r,fieldM_cons_zero]
  rw [priceBranch p c b tag,leafPR_M]
  simp only [fstPair,sndPair]
  rw [treePR_hit_M (i := 1) rawTag rfl]

#print axioms priceBranch
#print axioms actualPrice
end StockSponsor.PRA.Delayed.ExtPrice
