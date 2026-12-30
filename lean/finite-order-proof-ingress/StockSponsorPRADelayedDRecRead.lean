import StockSponsorPRADelayedDRecWire

/-! Arbitrary-model READ arm of the real DescRec. Used twice by the Nat
base (endpoint fields and exposed support), with no ordinary representative
of arbitrary model words and no recursive child in the READ arm. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace StockSponsor.PRA.Delayed.Numeric
open Aperture.PRA
open StockSponsor.Static (Rep Pack Task Clause Calc)
open StockSponsor.Static.Relate (D)
open RichGentzen (E)
variable {M : Type} [Ops M] [Model M]

theorem readD {J B : Type} [Pack J] [Pack B] {f : D → J → B} (op : Static.DRec.Rules f)
    (a b config out : M)
    (trace : BranchAllM (Static.DRec.readCase op).box (pairN (node2M 0 a b) config)
      (fun _ => False) (fun _ _ => True) (fun r => r = out)) :
    at1 (Static.DRec.run op).out.pr (pairN (node2M 0 a b) config) = out := by
  apply DRecWire.noCalls op _ out (i:=0) ?_ rfl trace
  rw [fstPair,node2M,headCons]

theorem ends_read (a b : M) :
    at1 (Static.DRec.run Static.endRules).out.pr (pairN (node2M 0 a b) Z) = pairN a b := by
  apply readD
  refine pure_all_M ?_
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure,id_eq,Static.DRec.readCase,Static.endRules]
  rw [Rep_pair_M,Rep_extract_M,Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair,
    fieldM_node2_1,fieldM_node2_2]

theorem ends_eval {X : Type} {u : X → Nat} {d : X → D} (p : Rep u d) (w a b : M)
    (h : at1 p.out.pr w = node2M 0 a b) : at1 p.D_ends.out.pr w = pairN a b := by
  unfold Rep.D_ends Static.DRec.applyAt
  rw [Rep_ofCode_M,Rep_pair_M,Rep_K_M,lit_zero,h,ends_read]

#print axioms readD
#print axioms ends_read
#print axioms ends_eval
end StockSponsor.PRA.Delayed.Numeric
