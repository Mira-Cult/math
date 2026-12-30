import StockModelCompilerAtlasValid

/-! Uniform arbitrary-model completion for the historical all-29 static
compiler. Both directions are bounded PR tables: forward parse and address
inequality, reverse genuine earlier completion. No recurrence quantifies over
contexts, nominal scopes or supplied child runs. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCompilerTotal
open Bridge Code
open StockModelSourceGrammar (Parsed)
open StockModelCompilerChild (prog seed fetched)
open StockModelOriginalCompiler (network quota)
open StockModelCompilerAtlas (atlasPR askAt)
open StockModelCompilerMenu (Packet)
open StockModelCompilerAtlasBounds (spread mono_rank spread_zero address_fits child_fits)
open StockModelCompilerAtlasValid (capPR cap_eval)
open StockModelReverseHeap (child order child_earlier original_index)
open StockModelInferTableAt (result result_at)
open StockModelIndexedAudit (localScore every_row)
open StockModelStaticPlanTick (launch)
variable {M : Type} [Ops M] [Model M]

def fetchPR : PR 1 := two (iterate prog)
  (one (StockSponsor.Static.period network.bound) (inc (one first (.proj 0))))
  (pair (consCode network.entry .zero) .zero)

theorem fetch (w : M) : at1 fetchPR w = fetched w := by
  let v := push w Fin.elim0
  have v0 : v 0 = w := rfl
  change eval fetchPR v = _
  unfold fetchPR consCode
  simp only [twoE,oneE,incE,pairE,Equations.proj,v0,Equations.zero,fE]
  rfl

def reverseIndex : PR 2 := sub (one capPR (.proj 0)) (inc (.proj 1))
def step : PR 3 := two atlasPR (two reverseIndex (.proj 2) (.proj 0)) (.proj 2)
def score : PR 3 := chooseZero (.proj 1) .zero (one first (one fetchPR (one pred (.proj 1))))

theorem row (r i : M) :
    result step r i = at2 atlasPR (StockModelCompilerAtlasBounds.cap (F r) ⊖ₚ S i) r := by
  rw [result_at]
  let v := push i (push (StockModelInferTableAt.rows step r i) (push r Fin.elim0))
  have v0 : v 0 = i := rfl
  have v2 : v 2 = r := rfl
  change eval step v = _
  unfold step
  rw [twoE,twoE,Equations.proj,Equations.proj,v2,v0]
  have c : at2 reverseIndex r i = StockModelCompilerAtlasBounds.cap (F r) ⊖ₚ S i := by
    let a := push r (push i Fin.elim0)
    have a0 : a 0 = r := rfl
    have a1 : a 1 = i := rfl
    change eval reverseIndex a = _
    unfold reverseIndex
    rw [subE,oneE,incE,Equations.proj,a0,Equations.proj,a1,cap_eval]
  rw [c]

theorem score_exact (r i w : M) :
    at3 score i w r = Z ↔ (w ≠ Z → F (fetched (P w)) = Z) := by
  let v := push i (push w (push r Fin.elim0))
  have v1 : v 1 = w := rfl
  change eval score v = Z ↔ _
  unfold score
  rw [chooseE,Equations.proj,v1]
  by_cases h : w = Z
  · rw [h,condZ,Equations.zero]
    exact ⟨fun _ q => False.elim (q rfl),fun _ => rfl⟩
  · rw [condNZ h,oneE,oneE,oneE,Equations.proj,v1,fE,predE,fetch]
    exact ⟨fun e _ => e,fun e => e h⟩

theorem restore (K i : M) (h : K ⊖ₚ S i ≠ Z) :
    order K (K ⊖ₚ S i) = i := by
  have e := addBack K (S i) h
  change (K ⊖ₚ S i) ⊕ₚ S i = K at e
  have a : S (K ⊖ₚ S i) ⊕ₚ i = K := by
    rw [addSucc,← addS,e]
  unfold order
  conv => lhs; lhs; rw [← a]
  exact cancelLeft _ _

theorem all_rows (r i : M) (parsed : Parsed .proof (F r)) :
    let w := at2 atlasPR (StockModelCompilerAtlasBounds.cap (F r) ⊖ₚ S i) r
    w ≠ Z → F (fetched (P w)) = Z := by
  rw [← row]
  apply (score_exact r i _).mp
  change localScore step score r i = Z
  apply every_row
  intro n prior
  apply (score_exact r n _).mpr
  rw [row]
  let K := StockModelCompilerAtlasBounds.cap (F r)
  let j := K ⊖ₚ S n
  let w := at2 atlasPR j r
  change w ≠ Z → _
  intro live
  have j0 : j ≠ Z := by
    intro q
    have w0 : w = Z := by unfold w; rw [q,StockModelCompilerAtlas.at_zero]
    exact live w0
  have shape : order K j = n := restore _ _ j0
  have wf := StockModelCompilerAtlasValid.sound r j parsed live
  have demand := (StockModelCompilerAtlasValid.catalogue _ wf.1).finish
  apply demand
  intro a x arm got
  have edge : at2 atlasPR (child j a) r = S x := by
    rw [StockModelCompilerAtlas.at_child r j a arm j0]
    change cond w Z (at2 askAt (P w) a) = _
    rw [condNZ live,got]
  have low := (StockModelCompilerAtlasValid.catalogue _ wf.1).advance a x arm got
  have cap' : spread (F x) (S (child j a)) ≤ₚ K := child_fits _ _ _ _ _ arm wf.2 low.1
  have fit : S (child j a) ≤ₚ K := address_fits _ _ _ cap'
  have prev : S (order K (child j a)) ≤ₚ n := by rw [← shape]; exact child_earlier _ _ _ j0 fit
  have q := (score_exact r (order K (child j a)) _).mp (prior _ prev)
  rw [row,show StockModelCompilerAtlasBounds.cap (F r) = K from rfl,original_index _ _ fit,edge,predS] at q
  exact q (Equations.nz _)

theorem exact (w : M) (parsed : Parsed .proof (F w)) : F (fetched w) = Z := by
  let K := StockModelCompilerAtlasBounds.cap (F w)
  have h : S (O : M) ≤ₚ K := by
    have m := mono_rank Z (F w) (S (O : M)) (leZ _)
    rw [spread_zero] at m
    exact m
  have final := all_rows w (order K O) parsed
  rw [show StockModelCompilerAtlasBounds.cap (F w) = K from rfl,original_index _ _ h,StockModelCompilerAtlas.root] at final
  dsimp only at final
  rw [predS] at final
  exact final (Equations.nz _)

#print axioms all_rows
#print axioms exact
end Aperture.PRA.StockModelCompilerTotal
