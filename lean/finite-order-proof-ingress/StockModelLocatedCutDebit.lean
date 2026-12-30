import StockModelPathCustody
import StockModelCutScopedDebit

/-! Original numeric Cut unit, without assumed child Plan lookup hits.
Protected pull maps and B still belong to the retained local custody
invariant; this lemma does not manufacture them from formula equality. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelLocatedCutDebit
open Bridge Code
open StockModelPathCustody (At)
open StockModelCutScopedDebit (before after leftView rightView)
open StockModelCutHandoff (runCut captured issued)
open StockModelCutSource (cutWord)
open StockModelSourceGrammar (Parsed)
open StockSponsor.Number (chargePR)
open StockLocalPayment (Window)
open StockWordFields (nth)
open StockStackScore (withTwo)
open StockNextRows (n3)
variable {M : Type} [Ops M] [Model M]

theorem exact (cfg j ctx phys a L R C control F g p A FL FR ml mr B : M)
    (own : At cfg p j (cutWord a L R) ctx phys)
    (parse : Parsed .proof (cutWord a L R)) :
    let l := leftView cfg F p A FL ml
    let r := rightView cfg F p A FR mr
    let c := n3 85 C control (withTwo 57 F g)
    let d := runCut c p A l r
    nth d 1 = C ∧ nth d 2 = r ∧ nth (issued d) 3 = l ∧
    nth (issued d) 4 = withTwo 57 F g ∧ tail (captured d) = g ∧
    Window (at1 chargePR c) (before cfg l r B) (after cfg d B) := by
  obtain ⟨lb,rb,lh,rh⟩ := StockModelPlanHits.both cfg p a L R ctx phys parse own.path_exact
  have t := StockModelCutScopedDebit.exact cfg j ctx a L R C control F g p A FL FR ml mr lb rb B
    own.positive parse own.heap_exact lh rh
  exact ⟨t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2.1,t.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2⟩

#print axioms exact
end Aperture.PRA.StockModelLocatedCutDebit
