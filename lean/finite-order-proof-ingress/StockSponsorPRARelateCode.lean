import StockSponsorPRACloseBound
import StockSponsorPRADelayedReadRankLinear
import SourceProofTransport.Sponsor.StockSponsorRelationPR

/-! Exact historical ASK entry and allowance. The historical large
allowance is unchanged; the read-only proof can use a smaller primitive
recursive induction rank while checking precisely the same returned word. -/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace StockSponsor.PRA.RelateCodeModel
open Aperture.PRA
open Aperture.Code (two)
open StockSponsor.Static (Rep Calc closeBound period tick)
open StockSponsor.Static.Relate (Need Job clauses weight ht_le)
open StockSponsor.PRA.Delayed
variable {M : Type} [Ops M] [Model M]

def rawAsk (s l a : M) := pairN Z (pairN s (pairN l a))
def rawMove (d s l v : M) := pairN O (pairN d (pairN s (pairN l v)))
abbrev rankPR := ReadLinear.rankPR

theorem calc_mul {X : Type} {u v w : X → Nat} (p : Calc u v) (q : Calc u w) (x : M) :
    at1 (p.mul q).pr x = timesM (at1 p.pr x) (at1 q.pr x) := by
  unfold at1 Static.Calc.mul; rw [twoE]; rfl

theorem calc_scale {X : Type} {u : X → Nat} {s : X → Z3Source.SortTy} (p : Rep u s) (x : M) :
    at1 p.scale.pr x = ReadLinear.scale (at1 p.out.pr x) := by
  unfold at1 Static.Rep.scale ReadLinear.scale; rw [incE,oneE] <;> rfl

theorem solve_eval {X : Type} {u : X → Nat} {s : X → Z3Source.SortTy}
    {l : X → Bool} {a : X → Need} (p : Rep u s) (legacy : Rep u l) (q : Rep u a) (x : M) :
    let k := rawAsk (at1 p.out.pr x) (at1 legacy.out.pr x) (at1 q.out.pr x)
    let limit := ReadLinear.askLimit (at1 p.out.pr x) (F (at1 q.out.pr x))
    at1 (legacy.Relate_solve p q).out.pr x =
      G (run (tick clauses.entry clauses.turn)
        (at1 (period clauses.bound) (S limit)) (launchM clauses.entry k Z)) := by
  intro k limit
  let j : X → Job := fun y => .ask (s y) (l y) (a y)
  let seed : Calc u (fun y => Static.code (j y)) :=
    (Static.K 0).zip (p.pair (legacy.pair q)).out
  let bound := p.scale.mul (((Static.K 3).mul q.Need_d.out).plus (Static.K 2))
  have fit (y : X) : weight (j y) ≤
      Static.Relate.scale (s y) * (3 * Static.code ((a y).d) + 2) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (ht_le (a y).d)) 2)
  let c' : Static.Clause (fun z : Job => Static.code z)
      (Static.Below (fun z : Job => Static.code z) weight Static.Relate.result)
      Static.Relate.result := clauses
  change at1 (closeBound c' j seed bound fit).pr x = _
  have value := closeBound_eval c' j seed bound fit x
  rw [value]
  have hseed : at1 seed.pr x = k := by
    simp only [seed,Calc_zip_M,Rep_pair_M,Calc_K_M,lit_zero,k,rawAsk] <;> rfl
  have hbound : at1 bound.pr x = limit := by
    simp only [bound,calc_mul,Calc_plus_M,Calc_K_M,calc_scale,Rep.Need_d,
      Rep.fieldsNeed,Rep_first_M,limit,ReadLinear.askLimit] <;> rfl
  rw [hseed,hbound] <;> rfl

#print axioms solve_eval
end StockSponsor.PRA.RelateCodeModel
