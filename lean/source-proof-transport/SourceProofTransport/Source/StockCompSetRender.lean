import SourceProofTransport.Source.StockCompSetSchedule

/-! The historical renderer's exact resolver and audited reconstruction once its separate bucket equation is available.
Private-name notation refers to the existing provider definitions; it
does not reproduce or change the executable provider. -/
namespace StockCompSetRender
open Z3Source RichGentzen RichGentzen.Signed StockLocalNumberCheck
open StockTheoryLeafEnvelope (Request Sealed Root)
open StockCompSourceEntrance StockCompGoodRosters StockCompCanonicalDirect
open StockSetMatrixCov (Plan)
open StockCompSetPlan (blueprint covPort Local)
open StockCompSetSchedule StockCompSetPrepared
open Lean in
local macro "compImpl(" t:ident ")" : term => do
  pure (← StockCompCanonicalDirect.internalIdent t.getId)
open Lean Parser.Tactic in
local macro "compSimp" t:ident " with " h:simpLemma,* : tactic => do
  let id ← StockCompCanonicalDirect.internalIdent t.getId
  `(tactic| simp [$id:ident,$h,*])

def output (r : Request) (t : SortTy) (a : Fm) (g0 p0 g1 p1 : Tree) : Tree :=
  StockCompLiteralJoin.pack r (.set t) a (StockCompLiteralJoin.good r (.set t) a g0 p0 g1 p1)

def answer (j : Job) (t : Tree) : compImpl(Answer) := compImpl(Answer.mk) j.route j.work.roof t

def answers (r : Request) (t : SortTy) (a : Fm) (p q : Plan) (g0 p0 g1 p1 : Tree) : List (compImpl(Answer)) :=
  [answer (jG r t a false) g0,answer (jC r t a false p) p0,
    answer (jG r t a true) g1,answer (jC r t a true q) p1]

theorem resolved {r : Request} {t : SortTy} {a : Fm} {p q : Plan} {g0 p0 g1 p1 : Tree}
    (h₀ : g0.audit r.context.length (Lo r (.set t) a false) = true)
    (h₁ : p0.audit r.context.length (Hi r (.set t) a false) = true)
    (h₂ : g1.audit r.context.length (Lo r (.set t) a true) = true)
    (h₃ : p1.audit r.context.length (Hi r (.set t) a true) = true) :
    compImpl(resolveAll) r.context.length (jobs r t a p q) [g0,p0,g1,p1] =
      some (answers r t a p q g0 p0 g1 p1) := by
  compSimp resolveAll with jobs,jG,jC,answers,answer,Need.roof,need,h₀,h₁,h₂,h₃

theorem filled {r : Request} {t : SortTy} {a : Fm} (h : Original r (.set t) a) (p q : Plan) (g0 p0 g1 p1 : Tree) :
    compImpl(fill) r.target [] (blueprint r t a p q).code (answers r t a p q g0 p0 g1 p1) =
      some (output r t a g0 p0 g1 p1,[]) := by
  let B := E.conj (g (.set t)) (matrix r (.set t) a)
  have ax : E.plug (x r (.set t) a) 0 B = .conj (.guard (.set t) (x r (.set t) a)) (E.plug (x r (.set t) a) 0 (matrix r (.set t) a)) :=
    StockCompLiteralJoin.betaBody trivial
  have ay : E.plug (y r (.set t) a) 0 B = .conj (.guard (.set t) (y r (.set t) a)) (E.plug (y r (.set t) a) 0 (matrix r (.set t) a)) :=
    StockCompLiteralJoin.betaBody trivial
  have ffirst : E.plug (x r (.set t) a) 0 (.all (t.level+1) (b0 r (.set t) a)) = .all (t.level+1) (b1 r (.set t) a) := rfl
  have fsecond : E.plug (y r (.set t) a) 0 (b1 r (.set t) a) = bare r (.set t) a := openR _ _ _ h
  simp only [B,x,y,SortTy.level,F0,goodRoof,StockCompSourceEntrance.roof,StockCompGroundPlug.packRoof,List.cons_append,List.nil_append] at ax ay ffirst fsecond
  compSimp fill with blueprint, StockCompSetPlan.good, StockCompSetPlan.direction, covPort, negImp,
    ffirst, fsecond, ax, ay, output, StockCompLiteralJoin.pack, StockCompLiteralJoin.good,
    StockCompLiteralJoin.arms, StockCanonicalSpec.impF, answers, answer, jG, jC, Smoke.goodPath,
    Smoke.covPath, need, Need.roof, l, u, bodyX, bodyY, Lo, Hi, D, C, F, F0,
    StockPALeavesSymbolicThree.rightF, goodRoof, StockCompSourceEntrance.roof, StockCompGroundPlug.packRoof,
    SortTy.level, x, y,Nat.zero_add,List.cons_append,List.nil_append,List.replicate_succ

/-- Original policy, not an inference of batch execution from recursive
leaf correctness. The explicit executable remaining equality is batch. -/
theorem renderEq {r : Request} {t : SortTy} {a : Fm} (h : Original r (.set t) a)
    {p q : Plan} {g0 p0 g1 p1 : Tree}
    (batch : StockTermRelationBuckets.solveBatch r.context.length
      ((jobs r t a p q).filterMap (fun j => j.work.exterior r.context.length)) = some [g0,p0,g1,p1])
    (h₀ : g0.audit r.context.length (Lo r (.set t) a false) = true)
    (h₁ : p0.audit r.context.length (Hi r (.set t) a false) = true)
    (h₂ : g1.audit r.context.length (Lo r (.set t) a true) = true)
    (h₃ : p1.audit r.context.length (Hi r (.set t) a true) = true) :
    render (blueprint r t a p q) = some (output r t a g0 p0 g1 p1) := by
  have check := StockCompLiteralJoin.packAudit h (StockCompLiteralJoin.goodCheck h
    (Bool.and_eq_true_iff.mp h₀).2 (Bool.and_eq_true_iff.mp h₁).2
    (Bool.and_eq_true_iff.mp h₂).2 (Bool.and_eq_true_iff.mp h₃).2)
  have F' : compImpl(fill) (blueprint r t a p q).source.target [] (blueprint r t a p q).code
      (answers r t a p q g0 p0 g1 p1) = some (output r t a g0 p0 g1 p1,[]) :=
    filled h p q g0 p0 g1 p1
  unfold render
  rw [exactRoster h p q]
  change (StockTermRelationBuckets.solveBatch r.context.length
    ((jobs r t a p q).filterMap (fun j => j.work.exterior r.context.length))).bind _ = _
  rw [batch]
  change (compImpl(resolveAll) r.context.length (jobs r t a p q) [g0,p0,g1,p1]).bind _ = _
  rw [resolved h₀ h₁ h₂ h₃]
  simp only [bind,Option.bind]
  rw [F']
  change (if (output r t a g0 p0 g1 p1).audit r.context.length r.target then some _ else none) = _
  rw [show (output r t a g0 p0 g1 p1).audit r.context.length r.target = true from check]
  rfl

/-- Actual complete signed literal at an original higher Comp source, with
all four original ordered work roots reconstructed. This is a source-only
material theorem, not a statement of the historical shared scheduler. -/
theorem sourceLiteral {R : Root} {path : Site} (s : Sealed R path) (t : SortTy) (a : Fm)
    (rule : s.request.rule = .comp (.set t) a) :
    ∃ (p : Blueprint) (jobs : List Job) (t' : Tree), prepareRequest s.request = some p ∧ p.roster = some jobs ∧
      t'.audit s.request.context.length s.request.target = true := by
  have h := original s (.set t) a rule
  obtain ⟨p,g0,p0,L,_,_,h₀,h₁⟩ := material s h false
  obtain ⟨q,g1,p1,M,_,_,h₂,h₃⟩ := material s h true
  exact ⟨blueprint s.request t a p q,jobs s.request t a p q,output s.request t a g0 p0 g1 p1,
    StockCompSetPlan.prepareEq h rule L M,exactRoster h p q,StockCompLiteralJoin.packAudit h
      (StockCompLiteralJoin.goodCheck h (Bool.and_eq_true_iff.mp h₀).2 (Bool.and_eq_true_iff.mp h₁).2
        (Bool.and_eq_true_iff.mp h₂).2 (Bool.and_eq_true_iff.mp h₃).2)⟩

end StockCompSetRender
