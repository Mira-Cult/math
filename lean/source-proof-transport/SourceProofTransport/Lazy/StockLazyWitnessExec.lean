import SourceProofTransport.Lazy.StockLazyLogicalPlan

set_option warningAsError true

namespace StockLazyWitnessExec
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockLazyShellLocal StockLazyLogicalPlan
open StockCanonicalArc (Hop Op)
open StockLazyRun (Negative Cmd Realization)

/-- Exact recorded witness port, not a guard Boolean or a term inferred
from a same-signed endpoint. -/
structure Port (k : Nat) (C : Frame) (s : Nat) (a w : E) where
  role : Role
  operand : Read C role (pos (.all s a))
  typed : w.kind k [] = some (.obj s)

def fromHop {k : Nat} {site : Site} {tag : Nat} {C : Frame} {h : Hop} {s : Nat} {a w : E}
    (p : PaidHop k site tag C h) (head : h.op = .allT s a w) : Port k C s a w := by
  rcases h with ⟨op,i⟩
  change op = .allT s a w at head
  subst op
  have ty : w.kind k [] = some (.obj s) := of_decide_eq_true p.constraint
  cases p.focus with
  | free _ impossible => contradiction
  | found _ m f _ actual q _ =>
    have e : m = pos (.all s a) := (Option.some.inj actual).symm
    exact ⟨f,Eq.mp (congrArg (Read C f) e) q,ty⟩

def nextRole {k s : Nat} {C : Frame} {a w : E} (p : Port k C s a w) : Role :=
  StockReadyAll.newRole C p.role 0

def activeRow {k s : Nat} {C : Frame} {a w : E} (p : Port k C s a w) : Row :=
  ⟨(nextRole p),pos (E.plug w 0 a)⟩

/-- The branch action itself is an actual typed sequent edit. Its
continuation does not materialize any proof; it stores the awakened
positive instance slot and the same selected consumer, lifted. -/
structure Held (R : StockTheoryLeafEnvelope.Root) (k : Nat) (C : Frame) where
  sort : Nat
  matrix : E
  term : E
  port : Port k C sort matrix term
  continuation : Cmd R k (activeRow port::C)

def activate {R : StockTheoryLeafEnvelope.Root} {k s : Nat} {C : Frame} {a w : E}
    (p : Port k C s a w) (q : Negative C (E.plug w 0 a)) : Held R k C :=
  ⟨s,a,w,p,.play (.neutralP ⟨0,rfl⟩) (q.lift (activeRow p))⟩

def Held.eager {R : StockTheoryLeafEnvelope.Root} {k : Nat} {C : Frame}
    (h : Held R k C) (o : Realization R k) : StockReadyAll.Action k C :=
  .allT h.sort h.matrix h.term (nextRole h.port) h.port.operand h.port.typed (h.continuation.eager o)

theorem activate_eager {R : StockTheoryLeafEnvelope.Root} {k s : Nat} {C : Frame}
    {a w : E} (o : Realization R k) (p : Port k C s a w) (q : Negative C (E.plug w 0 a)) :
    (activate (R:=R) p q).eager o =
      StockReadyAll.step (.play (.neutral p.operand) (.request w p.typed q.eager) (.nil (E.all s a))) := by
  cases q <;> rfl

/-- A lexical application pushed through a previous overlay; no old
source Request identity is rewritten. This holds for arbitrary finite
sort and arbitrary formula a, including nested same-sort binders. -/
theorem capturedApplication {k s : Nat} (rho : StockScopeReady.Ren k) (w a : E)
    (typed : w.kind k [] = some (.obj s)) :
    (paint (StockScopeReady.lookup rho) w).kind k [] = some (.obj s) ∧
    paint (StockScopeReady.lookup rho) (E.plug w 0 a) =
      E.plug (paint (StockScopeReady.lookup rho) w) 0 (paint (StockScopeReady.lookup rho) a) :=
  ⟨StockScopeReady.paint_kind rho typed,StockScopeReady.paintPlug rho w a 0⟩

/-- Rehosting the originating role and operand does not choose a
fresh source witness. The term stays the exact painted original. -/
def Port.paint {k s : Nat} {C : Frame} {a w : E} (p : Port k C s a w) (rho : StockScopeReady.Ren k) :
    Port k (StockScopeReady.mapFrame rho C) s (Internal.paint (StockScopeReady.lookup rho) a)
      (Internal.paint (StockScopeReady.lookup rho) w) :=
  ⟨p.role,StockScopeReady.readMap rho p.operand,StockScopeReady.paint_kind rho p.typed⟩

theorem Port.sameRead {k s : Nat} {C : Frame} {a w : E} (p : Port k C s a w)
    (rho : StockScopeReady.Ren k) :
    (p.paint rho).role = p.role ∧ (p.paint rho).operand.slot = p.operand.slot := ⟨rfl,rfl⟩


def application : Hop → Option E
  | ⟨.allT _ _ w,_⟩ => some w
  | _ => none

/-- This equality is forced by the actual authored two source constructors,
not by a lookup in a completed proof or by a separate clock stream. -/
theorem authoredWitness {F : StockLogicalInput23.Frame} {c : Ctx} {src dst : Site}
    {p : Pf} {x : StockCanonicalArcAll.WitnessWanted}
    (h : StockCanonicalArcAll.specializes F c src dst p = some x) :
    x.body.reads.filterMap application = [x.guardQuery.object] := by
  cases p <;> try simp [StockCanonicalArcAll.specializes] at h
  case allL s a w d =>
    cases eq : infer c (.allL s a w d) <;> cases sub : infer c d <;>
      simp [eq,sub] at h
    cases h
    rfl
  case exR s a w d =>
    cases eq : infer c (.exR s a w d) <;> cases sub : infer c d <;>
      simp [eq,sub] at h
    cases h
    rfl

/-- Dynamic proof work still has the exact typed frame at the selected
operation and the suspended tail. Earlier steps are not refetched. -/
structure AtApplication (k : Nat) (site : Site) (D : Frame) where
  tag : Nat
  frame : Frame
  sort : Nat
  matrix : E
  witness : E
  op : Hop
  sameOp : op.op = .allT sort matrix witness
  paid : PaidHop k site tag frame op
  remaining : List Hop
  tail : Walk k site (tag+1) (makeRows site frame tag (Op.added op.op)++frame) remaining D

def AtApplication.port {k : Nat} {site : Site} {D : Frame}
    (x : AtApplication k site D) : Port k x.frame x.sort x.matrix x.witness :=
  fromHop x.paid x.sameOp

def findApplication {k : Nat} {site : Site} {tag : Nat} {F D : Frame} {hs : List Hop}
    (w : Walk k site tag F hs D) : Option (AtApplication k site D) :=
  match w with
  | .done => none
  | @Walk.more _ _ n C _ h rest paid tail =>
    match he : h.op with
    | .allT s a w => some ⟨n,C,s,a,w,h,he,paid,rest,tail⟩
    | _ => findApplication tail
termination_by structural w

theorem foundApplication {k : Nat} {site : Site} {tag : Nat} {F D : Frame} {hs : List Hop}
    (w : Walk k site tag F hs D) (witness : E)
    (selected : hs.filterMap application = [witness]) :
    (findApplication w).map AtApplication.witness = some witness := by
  induction w with
  | done => simp at selected
  | @more tag frame roof h rest paid tail ih =>
    rcases h with ⟨op,i⟩
    cases op <;> simp_all [findApplication,application,List.filterMap_cons]
 
/-- Only the actual body route and its own prebooked guard packet suffice
to derive the selected port. No branch provider is inspected. -/
theorem fromCanonicalRoute {R : StockTheoryLeafEnvelope.Root} {k : Nat} {F : Frame}
    {u : Handle R k F} {x : StockCanonicalArcAll.WitnessWanted}
    (r : Route R k F u x.body)
    (authored : StockCanonicalArcAll.specializes (scopeFrame u.source.cursor)
      u.source.cursor.ctx u.source.path u.source.cursor.targetPath u.source.cursor.proof = some x) :
    (findApplication r.trace).map AtApplication.witness = some x.guardQuery.object :=
  foundApplication r.trace _ (authoredWitness authored)


/-- Direct source-Exec case (distinct from the subsequent play case).
It reads the actual captured producer, including a nonneutral family,
and stores its authored instantiation. No consumer or proof is guessed. -/
def capture {k : Nat} {C F : Frame} {s : Nat} {a w : E} (p : Port k F s a w)
    (env : StockReadyAll.Env k C F) : StockReadyAll.Env k C (activeRow p::F) :=
  .cons (.specOut w p.typed (env.read p.operand)) env

theorem capture_eager {k : Nat} {C F : Frame} {s : Nat} {a w : E}
    (p : Port k F s a w) (env : StockReadyAll.Env k C F)
    (K : StockReadyAll.SourceTree k (activeRow p::F)) :
    StockReadyAll.step (.exec (.allT s a w (nextRole p) p.operand p.typed K) env) =
      .go (.exec K (capture p env)) := rfl

/-- A route may give the fresh local row a *different role* from v2's
standalone neutral play. Do not equate names: use its actual recorded row
and compare exactly with v2's source AllT under this name. -/
def captureAt {k : Nat} {C D : Frame} {site : Site} (x : AtApplication k site D)
    (env : StockReadyAll.Env k C x.frame) :
    StockReadyAll.Env k C (makeRows site x.frame x.tag (Op.added x.op.op)++x.frame) := by
  rw [x.sameOp]
  exact .cons (.specOut x.witness x.port.typed (env.read x.port.operand)) env

theorem captureAt_keeps_scope {k : Nat} {C D : Frame} {site : Site} (x : AtApplication k site D)
    (e : StockReadyAll.Env k C x.frame) :
    Nonempty (StockReadyAll.Env k C (makeRows site x.frame x.tag (Op.added x.op.op)++x.frame)) :=
  ⟨captureAt x e⟩

#print axioms fromHop
#print axioms activate_eager
end StockLazyWitnessExec
