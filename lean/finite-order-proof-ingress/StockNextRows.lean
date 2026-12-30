import StockNumberExact
import StockPRAStackGo

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockNextRows
open Bridge Code
open StockWordFields (field_model match_model push_model)
open StockStackScore (withOne withTwo)
open StockStackGo (lit_eq)
open StockSponsor.Number (nextPR fillPR)
variable {M : Type} [Ops M] [Model M]

def n3 (tag : Nat) (a b c : M) : M := consN (lit tag) (consN a (consN b (consN c Z)))

theorem head1 (w : M) : StockWordFields.nth (withOne 1 w) 0 = (lit 1 : M) := by
  unfold withOne StockWordFields.nth StockWordFields.tailN
  rw [headCons]

theorem n3_fields (tag : Nat) (a b c : M) :
    StockWordFields.nth (n3 tag a b c) 0 = lit tag ∧
    StockWordFields.nth (n3 tag a b c) 1 = a ∧
    StockWordFields.nth (n3 tag a b c) 2 = b ∧
    StockWordFields.nth (n3 tag a b c) 3 = c := by
  simp [n3,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]

theorem withTwo_fields (tag : Nat) (a b : M) :
    StockWordFields.nth (withTwo tag a b) 0 = lit tag ∧
    StockWordFields.nth (withTwo tag a b) 1 = a ∧
    StockWordFields.nth (withTwo tag a b) 2 = b := by
  simp [withTwo,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]

theorem next_cap (b : M) : at1 nextPR (withOne 1 b) = S b := by
  let q := push (withOne 1 b) Fin.elim0
  have v : q 0 = withOne 1 b := rfl
  have f : StockWordFields.nth (withOne 1 b) 1 = b := by
    simp [withOne,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]
  change eval nextPR q = _
  unfold nextPR
  simp only [match_model,field_model,Equations.proj,v,head1,ite_true,incE,f]

theorem next_both (s l r : M) :
    at1 nextPR (n3 2 s l r) = S (cond s l r) := by
  let q := push (n3 2 s l r) Fin.elim0
  have v : q 0 = n3 2 s l r := rfl
  have f := n3_fields 2 s l r
  change eval nextPR q = _
  unfold nextPR
  simp only [match_model,field_model,Equations.proj,v,f.1,f.2.1,f.2.2.1,f.2.2.2,
    lit_eq,ite_true,incE,chooseE]
  rfl

theorem next_actual_apply (p g x : M) :
    at1 nextPR (withTwo 3 (withTwo 2 p g) x) = S (at2 fillPR p (consN x g)) := by
  let q := push (withTwo 3 (withTwo 2 p g) x) Fin.elim0
  have v : q 0 = withTwo 3 (withTwo 2 p g) x := rfl
  have f := withTwo_fields 3 (withTwo 2 p g) x
  have h := withTwo_fields 2 p g
  change eval nextPR q = _
  unfold nextPR
  simp only [match_model,field_model,Equations.proj,v,f.1,f.2.1,f.2.2,h.1,h.2.1,h.2.2,
    lit_eq,ite_true,incE,twoE,push_model]
  rfl

theorem coin_cap (b : M) :
    StockPaidStrip.withdraw nextPR O (withOne 1 b) = S b := by
  unfold StockPaidStrip.withdraw
  rw [O,runS,runZ,StockPaidStrip.optional_some,next_cap]

theorem coin_selected_apply (p g x : M) :
    StockPaidStrip.withdraw nextPR O (withTwo 3 (withTwo 2 p g) x) =
      S (at2 fillPR p (consN x g)) := by
  unfold StockPaidStrip.withdraw
  rw [O,runS,runZ,StockPaidStrip.optional_some,next_actual_apply]

#print axioms coin_selected_apply
end Aperture.PRA.StockNextRows
