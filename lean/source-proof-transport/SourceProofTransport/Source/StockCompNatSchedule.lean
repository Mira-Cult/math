import SourceProofTransport.Source.StockCompNatPlan
import SourceProofTransport.Source.StockCompTwoNatBatch

/-! Concrete original proof planner: four real, ordered holes, two rank-zero
Good recipes and two prepared covariance recipes. -/
namespace StockCompNatSchedule
open Z3Source RichGentzen RichGentzen.Signed StockGroundTarget
open StockTheoryLeafEnvelope (Request)
open StockCompSourceEntrance StockCompGoodRosters StockCompCanonicalDirect
open StockCompNatDirections (observed)
open StockNatMatrixCov (Plan)
open StockCompNatPlan (blueprint covPort)
open Lean in
local macro "compImpl(" t:ident ")" : term => do
  pure (← StockCompCanonicalDirect.internalIdent t.getId)

def jG (r : Request) (a : Fm) (v : Bool) : Job :=
  ⟨Smoke.goodPath v.toNat,.good (StockCompNatNeed.need r a v)⟩
def jC (r : Request) (a : Fm) (v : Bool) (p : Plan) : Job :=
  ⟨Smoke.covPath .nat v.toNat,.nat (observed r a v) p⟩
def jobs (r : Request) (a : Fm) (p q : Plan) : List Job :=
  [jG r a false,jC r a false p,jG r a true,jC r a true q]

theorem directionSchedule (r : Request) (a : Fm) (v : Bool) (p : Plan) (site : Site) :
    schedule (C r .nat a v) site (StockCompNatPlan.direction r a v p) =
      some [⟨site++List.replicate 3 0++[0],.good (StockCompNatNeed.need r a v)⟩,
        ⟨site++List.replicate 3 0++[1,0,0],.nat (observed r a v) p⟩] := by
  let B := E.conj (g .nat) (matrix r .nat a)
  have L : E.plug (l r .nat a v) 0 B =
      .conj (.number (l r .nat a v)) (bodyX r .nat a v) :=
    StockCompLiteralJoin.betaBody (by cases v <;> trivial)
  have R : E.plug (u r .nat a v) 0 B =
      .conj (.number (u r .nat a v)) (bodyY r .nat a v) :=
    StockCompLiteralJoin.betaBody (by cases v <;> trivial)
  have left : neg (.number (u r .nat a v))::neg (E.plug (u r .nat a v) 0 B)::
      pos (.number (l r .nat a v))::pos (bodyX r .nat a v)::pos (E.plug (l r .nat a v) 0 B)::C r .nat a v =
      (StockCompNatNeed.need r a v).roof := by rw [L,R]; rfl
  have right : (observed r a v) =
      pos (.number (y r .nat a))::pos (.eq (x r .nat a) (y r .nat a))::pos (.number (x r .nat a))::
      pos (.conj (.number (y r .nat a)) (.eq (x r .nat a) (y r .nat a)))::
      neg (bodyY r .nat a v)::neg (E.plug (u r .nat a v) 0 B)::
      pos (.number (l r .nat a v))::pos (bodyX r .nat a v)::pos (E.plug (l r .nat a v) 0 B)::C r .nat a v := by
    rw [L,R]
    rfl
  change schedule (C r .nat a v) site
    (.betaT 0 B (l r .nat a v) (.andT (.number (l r .nat a v)) (bodyX r .nat a v)
        (.betaF 0 B (u r .nat a v) (.andF (.number (u r .nat a v)) (bodyY r .nat a v)
          (.request (.good (StockCompNatNeed.need r a v))) (covPort r a v p))))) = _
  simp only [covPort,schedule,Need.roof,left,← right,ite_true,
    List.replicate_succ,List.replicate_zero,List.append_assoc,List.nil_append,
    List.cons_append]
  rfl

theorem goodSchedule {r : Request} {a : Fm} (h : Original r .nat a)
    (p q : Plan) (site : Site) :
    schedule (goodRoof r .nat a) site (StockCompNatPlan.good r a p q) = some
      [⟨site++List.replicate 5 0++[0]++List.replicate 6 0++[0],.good (StockCompNatNeed.need r a false)⟩,
       ⟨site++List.replicate 5 0++[0]++List.replicate 6 0++[1,0,0],.nat (observed r a false) p⟩,
       ⟨site++List.replicate 5 0++[1]++List.replicate 6 0++[0],.good (StockCompNatNeed.need r a true)⟩,
       ⟨site++List.replicate 5 0++[1]++List.replicate 6 0++[1,0,0],.nat (observed r a true) q⟩] := by
  let S := site++List.replicate 5 0
  have L := directionSchedule r a false p (S++[0]++List.replicate 3 0)
  have R := directionSchedule r a true q (S++[1]++List.replicate 3 0)
  let seed := x r .nat a
  let next := y r .nat a
  have ffirst : E.plug seed 0 (.all 0 (b0 r .nat a)) = .all 0 (b1 r .nat a) := rfl
  have fsecond : E.plug next 0 (b1 r .nat a) = bare r .nat a := openR _ _ _ h
  simp only [StockCompNatPlan.good,schedule.eq_9]
  rw [show E.plug (E.p 0 (bound (goodRoof r .nat a))) 0 (.all 0 (b0 r .nat a)) = .all 0 (b1 r .nat a) from ffirst]
  rw [show E.plug (E.p 0 (bound (F0 r .nat a))) 0 (b1 r .nat a) = bare r .nat a from fsecond]
  simp only [negImp,schedule.eq_4,schedule.eq_5,schedule.eq_3,schedule.eq_6]
  dsimp only [S] at L R
  simp only [List.replicate_succ,List.replicate_zero,List.append_assoc,List.cons_append,List.nil_append] at L R ⊢
  simp only [C, Bool.false_eq_true, ite_false, ite_true, StockPALeavesSymbolicThree.rightF,
    F,F0,SortTy.level,List.cons_append,List.nil_append] at L R
  rw [L]
  simp only [bind,Option.bind,R]
  rfl

theorem exactRoster {r : Request} {a : Fm} (h : Original r .nat a) (p q : Plan) :
    (blueprint r a p q).roster = some (jobs r a p q) := by
  simp only [Blueprint.roster,blueprint,schedule.eq_4,schedule.eq_7,schedule.eq_3,schedule.eq_6,schedule.eq_1]
  change (schedule (goodRoof r .nat a) (List.replicate 4 0) (StockCompNatPlan.good r a p q)).bind
    (fun l => some (l++[])) = _
  rw [goodSchedule h]
  rfl

end StockCompNatSchedule
