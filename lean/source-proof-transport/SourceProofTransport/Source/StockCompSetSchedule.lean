import SourceProofTransport.Source.StockCompSetPlan

/-! Concrete original proof planner: four real, ordered holes, two rank-zero
Good recipes and two prepared covariance recipes. -/
namespace StockCompSetSchedule
open Z3Source RichGentzen RichGentzen.Signed StockGroundTarget
open StockTheoryLeafEnvelope (Request)
open StockCompSourceEntrance StockCompGoodRosters StockCompCanonicalDirect
open StockSetMatrixCov (Plan)
open StockCompSetPlan (blueprint covPort)
open StockCompSetPrepared (need)
open Lean in
local macro "compImpl(" t:ident ")" : term => do
  pure (← StockCompCanonicalDirect.internalIdent t.getId)

def jG (r : Request) (t : SortTy) (a : Fm) (v : Bool) : Job :=
  ⟨Smoke.goodPath v.toNat,.good (need r t a v)⟩
def jC (r : Request) (t : SortTy) (a : Fm) (v : Bool) (p : Plan) : Job :=
  ⟨Smoke.covPath (.set t) v.toNat,.set (Hi r (.set t) a v) p⟩
def jobs (r : Request) (t : SortTy) (a : Fm) (p q : Plan) : List Job :=
  [jG r t a false,jC r t a false p,jG r t a true,jC r t a true q]

theorem directionSchedule (r : Request) (t : SortTy) (a : Fm) (v : Bool) (p : Plan) (site : Site) :
    schedule (C r (.set t) a v) site (StockCompSetPlan.direction r t a v p) =
      some [⟨site++List.replicate 3 0++[0],.good (need r t a v)⟩,
        ⟨site++List.replicate 3 0++[1],.set (Hi r (.set t) a v) p⟩] := by
  let B := E.conj (g (.set t)) (matrix r (.set t) a)
  have L : E.plug (l r (.set t) a v) 0 B =
      .conj (.guard (.set t) (l r (.set t) a v)) (bodyX r (.set t) a v) :=
    StockCompLiteralJoin.betaBody (by cases v <;> trivial)
  have R : E.plug (u r (.set t) a v) 0 B =
      .conj (.guard (.set t) (u r (.set t) a v)) (bodyY r (.set t) a v) :=
    StockCompLiteralJoin.betaBody (by cases v <;> trivial)
  have left : neg (.guard (.set t) (u r (.set t) a v))::neg (E.plug (u r (.set t) a v) 0 B)::
      pos (.guard (.set t) (l r (.set t) a v))::pos (bodyX r (.set t) a v)::pos (E.plug (l r (.set t) a v) 0 B)::C r (.set t) a v =
      (need r t a v).roof := by rw [L,R]; rfl
  have right : Hi r (.set t) a v =
      neg (bodyY r (.set t) a v)::neg (E.plug (u r (.set t) a v) 0 B)::
      pos (.guard (.set t) (l r (.set t) a v))::pos (bodyX r (.set t) a v)::
      pos (E.plug (l r (.set t) a v) 0 B)::C r (.set t) a v := by rw [L,R]; rfl
  change schedule (C r (.set t) a v) site
    (.betaT (t.level+1) B (l r (.set t) a v) (.andT (.guard (.set t) (l r (.set t) a v)) (bodyX r (.set t) a v)
        (.betaF (t.level+1) B (u r (.set t) a v) (.andF (.guard (.set t) (u r (.set t) a v)) (bodyY r (.set t) a v)
          (.request (.good (need r t a v))) (covPort r t a v p))))) = _
  simp only [covPort,schedule,Need.roof,left,← right,ite_true,
    List.replicate_succ,List.replicate_zero,List.append_assoc,List.nil_append,
    List.cons_append]
  rfl

theorem goodSchedule {r : Request} {t : SortTy} {a : Fm} (h : Original r (.set t) a)
    (p q : Plan) (site : Site) :
    schedule (goodRoof r (.set t) a) site (StockCompSetPlan.good r t a p q) = some
      [⟨site++List.replicate 5 0++[0]++List.replicate 6 0++[0],.good (need r t a false)⟩,
       ⟨site++List.replicate 5 0++[0]++List.replicate 6 0++[1],.set (Hi r (.set t) a false) p⟩,
       ⟨site++List.replicate 5 0++[1]++List.replicate 6 0++[0],.good (need r t a true)⟩,
       ⟨site++List.replicate 5 0++[1]++List.replicate 6 0++[1],.set (Hi r (.set t) a true) q⟩] := by
  let S := site++List.replicate 5 0
  have L := directionSchedule r t a false p (S++[0]++List.replicate 3 0)
  have R := directionSchedule r t a true q (S++[1]++List.replicate 3 0)
  let seed := x r (.set t) a
  let next := y r (.set t) a
  have ffirst : E.plug seed 0 (.all (t.level+1) (b0 r (.set t) a)) = .all (t.level+1) (b1 r (.set t) a) := rfl
  have fsecond : E.plug next 0 (b1 r (.set t) a) = bare r (.set t) a := openR _ _ _ h
  simp only [StockCompSetPlan.good,schedule.eq_9]
  rw [show E.plug (E.p (t.level+1) (bound (goodRoof r (.set t) a))) 0 (.all (t.level+1) (b0 r (.set t) a)) = .all (t.level+1) (b1 r (.set t) a) from ffirst]
  rw [show E.plug (E.p (t.level+1) (bound (F0 r (.set t) a))) 0 (b1 r (.set t) a) = bare r (.set t) a from fsecond]
  simp only [negImp,schedule.eq_4,schedule.eq_5,schedule.eq_3,schedule.eq_6]
  dsimp only [S] at L R
  simp only [List.replicate_succ,List.replicate_zero,List.append_assoc,List.cons_append,List.nil_append] at L R ⊢
  simp only [C, Bool.false_eq_true, ite_false, ite_true, StockPALeavesSymbolicThree.rightF,
    F,F0,SortTy.level,List.cons_append,List.nil_append] at L R
  rw [L]
  simp only [bind,Option.bind,R]
  rfl

theorem exactRoster {r : Request} {t : SortTy} {a : Fm} (h : Original r (.set t) a) (p q : Plan) :
    (blueprint r t a p q).roster = some (jobs r t a p q) := by
  simp only [Blueprint.roster,blueprint,schedule.eq_4,schedule.eq_7,schedule.eq_3,schedule.eq_6,schedule.eq_1]
  change (schedule (goodRoof r (.set t) a) (List.replicate 4 0) (StockCompSetPlan.good r t a p q)).bind
    (fun l => some (l++[])) = _
  rw [goodSchedule h]
  rfl

end StockCompSetSchedule
