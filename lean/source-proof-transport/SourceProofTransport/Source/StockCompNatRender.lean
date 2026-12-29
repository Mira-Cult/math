import SourceProofTransport.Source.StockCompNatSchedule
import SourceProofTransport.Source.StockCompNatPreflight

/-! The historical renderer's exact resolver and audited reconstruction.
Private-name notation refers to the existing provider definitions; it
does not reproduce or change the executable provider. -/
namespace StockCompNatRender
open Z3Source RichGentzen RichGentzen.Signed StockLocalNumberCheck
open StockTheoryLeafEnvelope (Request Sealed Root)
open StockCompSourceEntrance StockCompGoodRosters StockCompCanonicalDirect
open StockCompNatDirections (observed four)
open StockNatMatrixCov (Plan)
open StockCompNatPlan (blueprint covPort Local)
open StockCompNatSchedule
open Lean in
local macro "compImpl(" t:ident ")" : term => do
  pure (← StockCompCanonicalDirect.internalIdent t.getId)
open Lean Parser.Tactic in
local macro "compSimp" t:ident " with " h:simpLemma,* : tactic => do
  let id ← StockCompCanonicalDirect.internalIdent t.getId
  `(tactic| simp [$id:ident,$h,*])

def covTree (r : Request) (a : Fm) (p : Tree) : Tree :=
  let X := x r .nat a
  let Y := y r .nat a
  .andT (.number X) (.conj (.number Y) (.eq X Y)) (.andT (.number Y) (.eq X Y) p)

theorem checkedCov {r : Request} {a : Fm} {v : Bool} {p : Tree}
    (h : p.audit r.context.length (observed r a v) = true) :
    (covTree r a p).check r.context.length (Hi r .nat a v) = true := by
  let X := x r .nat a
  let Y := y r .nat a
  let C := Hi r .nat a v
  have principal : pos (.conj (.number X) (.conj (.number Y) (.eq X Y))) ∈ C :=
    List.mem_iff_getElem?.mpr ⟨11,(exactPorts r .nat a v).2.2.1⟩
  have branch : (Tree.andT (.number Y) (.eq X Y) p).check r.context.length
      (pos (.number X)::pos (.conj (.number Y) (.eq X Y))::C) = true :=
    andTChecked (List.Mem.tail _ (List.Mem.head _)) (Bool.and_eq_true_iff.mp h).2
  exact andTChecked principal branch

def output (r : Request) (a : Fm) (g0 p0 g1 p1 : Tree) : Tree :=
  StockCompLiteralJoin.pack r .nat a
    (StockCompLiteralJoin.good r .nat a g0 (covTree r a p0) g1 (covTree r a p1))

def answer (j : Job) (t : Tree) : compImpl(Answer) := compImpl(Answer.mk) j.route j.work.roof t

def answers (r : Request) (a : Fm) (p q : Plan) (g0 p0 g1 p1 : Tree) : List (compImpl(Answer)) :=
  [answer (jG r a false) g0,answer (jC r a false p) p0,
    answer (jG r a true) g1,answer (jC r a true q) p1]

theorem resolved {r : Request} {a : Fm} {p q : Plan} {g0 p0 g1 p1 : Tree}
    (l : Local r a false p p0) (rr : Local r a true q p1)
    (g0ok : g0.audit r.context.length (Lo r .nat a false) = true)
    (g1ok : g1.audit r.context.length (Lo r .nat a true) = true) :
    compImpl(resolveAll) r.context.length (jobs r a p q) [g0,g1] =
      some (answers r a p q g0 p0 g1 p1) := by
  have L := l.2.1
  have lOK := l.2.2
  have R := rr.2.1
  have rOK := rr.2.2
  compSimp resolveAll with jobs, jG, jC, answers, answer, Need.roof, StockCompNatNeed.need, L, R, lOK, rOK, g0ok, g1ok

theorem filled {r : Request} {a : Fm} (h : Original r .nat a) (p q : Plan) (g0 p0 g1 p1 : Tree) :
    compImpl(fill) r.target [] (blueprint r a p q).code (answers r a p q g0 p0 g1 p1) =
      some (output r a g0 p0 g1 p1,[]) := by
  let B := E.conj (g .nat) (matrix r .nat a)
  have ax : E.plug (x r .nat a) 0 B = .conj (.number (x r .nat a)) (E.plug (x r .nat a) 0 (matrix r .nat a)) :=
    StockCompLiteralJoin.betaBody trivial
  have ay : E.plug (y r .nat a) 0 B = .conj (.number (y r .nat a)) (E.plug (y r .nat a) 0 (matrix r .nat a)) :=
    StockCompLiteralJoin.betaBody trivial
  have ffirst : E.plug (x r .nat a) 0 (.all 0 (b0 r .nat a)) = .all 0 (b1 r .nat a) := rfl
  have fsecond : E.plug (y r .nat a) 0 (b1 r .nat a) = bare r .nat a := openR _ _ _ h
  simp only [B,x,y,SortTy.level,F0,goodRoof,StockCompSourceEntrance.roof,StockCompGroundPlug.packRoof,Nat.zero_add,List.cons_append,List.nil_append] at ax ay ffirst fsecond
  compSimp fill with blueprint, StockCompNatPlan.good, StockCompNatPlan.direction, covPort, negImp,
    ffirst, fsecond, ax, ay, output, StockCompLiteralJoin.pack, StockCompLiteralJoin.good,
    StockCompLiteralJoin.arms, covTree, StockCanonicalSpec.impF, answers, answer, jG, jC, Smoke.goodPath,
    Smoke.covPath, StockCompNatNeed.need, Need.roof, l, u, bodyX, bodyY, Lo, Hi, D, C, F, F0,
    StockPALeavesSymbolicThree.rightF, goodRoof, StockCompSourceEntrance.roof, StockCompGroundPlug.packRoof,
    observed, four, SortTy.level, x, y, E.guard.eq_1,Nat.zero_add,List.cons_append,List.nil_append,List.replicate_succ

theorem renderEq {r : Request} {a : Fm} (h : Original r .nat a) {p q : Plan} {g0 p0 g1 p1 : Tree}
    (L : Local r a false p p0) (Q : Local r a true q p1)
    (G0 : StockBucketTinyProof.NatPremises r.context.length (StockCompNatNeed.need r a false) g0)
    (G1 : StockBucketTinyProof.NatPremises r.context.length (StockCompNatNeed.need r a true) g1)
    (check : (output r a g0 p0 g1 p1).audit r.context.length r.target = true) :
    render (blueprint r a p q) = some (output r a g0 p0 g1 p1) := by
  let t := output r a g0 p0 g1 p1
  have plan := exactRoster h p q
  have batch := StockCompTwoNatBatch.complete G0 G1

  unfold render
  rw [plan]
  change (StockTermRelationBuckets.solveBatch r.context.length
    [StockCompTwoNatBatch.ext r.context.length (StockCompNatNeed.need r a false),
     StockCompTwoNatBatch.ext r.context.length (StockCompNatNeed.need r a true)]).bind _ = _
  rw [batch]
  change (compImpl(resolveAll) r.context.length (jobs r a p q) [g0,g1]).bind _ = _
  rw [resolved L Q G0.checked G1.checked]
  have F' : compImpl(fill) (blueprint r a p q).source.target [] (blueprint r a p q).code
      (answers r a p q g0 p0 g1 p1) = some (t,[]) := filled h p q g0 p0 g1 p1
  simp only [bind,Option.bind]
  rw [F']
  change (if t.audit r.context.length r.target then some t else none) = _
  rw [check]
  rfl

theorem complete {R : Root} {path : Site} (s : Sealed R path) (a : Fm) (rule : s.request.rule = .comp .nat a) :
    ∃ t, t.audit s.request.context.length s.request.target = true ∧
      StockCompCanonicalDirect.kit s.request = some ⟨s.request,StockLogicalBase.embed t⟩ := by
  let r := s.request
  have h := original s .nat a rule
  obtain ⟨p,p0,L⟩ := StockCompNatPlan.localMaterial h false
  obtain ⟨q,p1,Q⟩ := StockCompNatPlan.localMaterial h true
  obtain ⟨g0,G0⟩ := StockCompNatNeed.rank0 h false
  obtain ⟨g1,G1⟩ := StockCompNatNeed.rank0 h true
  let t := output r a g0 p0 g1 p1
  have good := StockCompLiteralJoin.goodCheck h (Bool.and_eq_true_iff.mp G0.checked).2 (checkedCov L.2.2)
    (Bool.and_eq_true_iff.mp G1.checked).2 (checkedCov Q.2.2)
  have check : t.audit r.context.length r.target = true := StockCompLiteralJoin.packAudit h good
  have B := StockCompNatPreflight.prepareEq h rule L Q
  have run := renderEq h L Q G0 G1 check
  refine ⟨t,check,?_⟩
  change kit r = some ⟨r,StockLogicalBase.embed t⟩
  unfold kit
  rw [B]
  simp only [bind,Option.bind,run]
  rfl

end StockCompNatRender
