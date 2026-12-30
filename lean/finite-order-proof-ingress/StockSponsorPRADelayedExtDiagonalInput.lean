import StockSponsorPRARelateCode
import StockSponsorPRADelayedExtWire

/-! Source-only specialization of the existing exact arbitrary-model
Relation solver equation to the actual Ext ASK: successor sort,
legacy=false, descriptor diag(x,y), good=false, actual retained roof.
The solver and its budget are exactly the existing compiled program. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed.ExtDiagonalInput
open Aperture.PRA
open StockSponsor.Static (Rep Clause period tick)
open StockSponsor.Static.Relate (clauses)
open StockSponsor.PRA.RelateCodeModel (solve_eval rawAsk)
open StockSponsor.PRA.Delayed.ReadLinear (askLimit)
open RichGentzen (E Br)
open Z3Source (SortTy)

variable {M : Type} [Ops M] [Model M]
variable {X : Type} {u : X → Nat} {s : X → SortTy} {x y : X → E} {C : X → Br}

theorem zeroFlag (z : M) :
    at1 (Rep.Bool_false (u := u)).out.pr z = Z := by
  unfold Rep.Bool_false
  rw [Calc_K_M,lit_zero]

theorem diagDescriptor (hx : Rep u x) (hy : Rep u y) (z : M) :
    at1 (hx.D_diag hy).out.pr z =
      node2M 4 (at1 hx.out.pr z) (at1 hy.out.pr z) :=
  args2_M 4 hx.out hy.out z

theorem exactNeed (hx : Rep u x) (hy : Rep u y) (roof : Rep u C) (z : M) :
    at1 ((hx.D_diag hy).Need_mk Rep.Bool_false roof).out.pr z =
      pairN (node2M 4 (at1 hx.out.pr z) (at1 hy.out.pr z)) (pairN Z (at1 roof.out.pr z)) := by
  unfold StockSponsor.Static.Rep.Need_mk
  rw [Rep_pair_M,Rep_pair_M,diagDescriptor,zeroFlag]

theorem actualSolve (elem : Rep u s) (hx : Rep u x) (hy : Rep u y) (roof : Rep u C) (z : M) :
    let n := S (at1 elem.out.pr z)
    let d := node2M 4 (at1 hx.out.pr z) (at1 hy.out.pr z)
    let a := pairN d (pairN Z (at1 roof.out.pr z))
    let k := rawAsk n Z a
    at1 (Rep.Bool_false.Relate_solve elem.sortSet ((hx.D_diag hy).Need_mk Rep.Bool_false roof)).out.pr z =
      G (run (tick clauses.entry clauses.turn)
        (at1 (period clauses.bound) (S (askLimit n d)))
        (launchM clauses.entry k Z)) := by
  dsimp only
  rw [solve_eval]
  rw [ExtWire.sortSet,zeroFlag,exactNeed,fstPair]

#print axioms exactNeed
#print axioms actualSolve
end StockSponsor.PRA.Delayed.ExtDiagonalInput
