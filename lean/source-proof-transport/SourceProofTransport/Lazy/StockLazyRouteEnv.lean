import SourceProofTransport.Lazy.StockLazyLogicalExec
import SourceProofTransport.Lazy.StockLazyWitnessExec

set_option warningAsError true

namespace StockLazyRouteEnv
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal StockLazyLogicalPlan
open StockCanonicalArc (Op Hop Wanted)

def principalRead {C : Frame} {h : Hop} (v : StockLazyLogicalPlan.Port C h)
    {m : Signed} (e : h.op.principal = some m) : (r : Role) × Read C r m := by
  cases v with
  | free _ impossible => simp [impossible] at e
  | found _ sign r _ isSign q _ =>
    have same : sign = m := Option.some.inj (isSign.symm.trans e)
    exact ⟨r,Eq.mp (congrArg (Read C r) same) q⟩

def Grow (site : Site) (tag : Nat) (F : Frame) (h : Hop) : Frame :=
  makeRows site F tag (Op.added h.op) ++ F

/-- An environment extension runs only the true direct instructions.
The other branch is typed and not an execution success. -/
inductive Extension (k : Nat) (C : Frame) (site : Site) (tag : Nat) (F : Frame) (h : Hop) where
  | ready : StockReadyAll.Env k C (Grow site tag F h) → Extension k C site tag F h
  | needsApplication : PaidHop k site tag F h → Extension k C site tag F h

def extend {k : Nat} {C F : Frame} {site : Site} {tag : Nat} {h : Hop}
    (p : PaidHop k site tag F h) (g : StockReadyAll.Env k C F) :
    Extension k C site tag F h := by
  cases h with
  | mk op i =>
    cases op with
    | notT a =>
      let q := principalRead p.focus (m:=pos (.neg a)) rfl
      exact .ready (.cons (.negOut (g.read q.2)) g)
    | notF a =>
      let q := principalRead p.focus (m:=neg (.neg a)) rfl
      exact .ready (.cons (.posOut (g.read q.2)) g)
    | allT s a w =>
      let q := StockLazyWitnessExec.fromHop p (s:=s) (a:=a) (w:=w) rfl
      exact .ready (.cons (.specOut w q.typed (g.read q.operand)) g)
    | andT a b =>
      let q := principalRead p.focus (m:=pos (.conj a b)) rfl
      match g.read q.2 with
      | .pair u v => exact .ready (.cons u (.cons v g))
      | _ => exact .needsApplication p
    | cutL _ | cutR _ | andF1 _ _ | andF2 _ _ | fresh _ _ _ =>
      exact .needsApplication p

def localRole (site : Site) (tag : Nat) (F : Frame) := edgeRole (site++[tag]) F 0

/-- These are actual source Exec equations on an arbitrary held operand,
not play-head equations restricted to neutral operands. -/
theorem notT_exec {k : Nat} {C F : Frame} {site : Site} {tag : Nat} {a : E}
    {r : Role} (p : Read F r (pos (.neg a))) (g : StockReadyAll.Env k C F)
    (K : StockReadyAll.SourceTree k (⟨localRole site tag F,neg a⟩::F)) :
    StockReadyAll.step (.exec (.notT a _ p K) g) =
      .go (.exec K (.cons (.negOut (g.read p)) g)) := rfl

theorem notF_exec {k : Nat} {C F : Frame} {site : Site} {tag : Nat} {a : E}
    {r : Role} (p : Read F r (neg (.neg a))) (g : StockReadyAll.Env k C F)
    (K : StockReadyAll.SourceTree k (⟨localRole site tag F,pos a⟩::F)) :
    StockReadyAll.step (.exec (.notF a _ p K) g) =
      .go (.exec K (.cons (.posOut (g.read p)) g)) := rfl

theorem allT_exec {k s : Nat} {C F : Frame} {site : Site} {tag : Nat} {a w : E}
    (p : StockLazyWitnessExec.Port k F s a w) (g : StockReadyAll.Env k C F)
    (K : StockReadyAll.SourceTree k (⟨localRole site tag F,pos (E.plug w 0 a)⟩::F)) :
    StockReadyAll.step (.exec (.allT s a w _ p.operand p.typed K) g) =
      .go (.exec K (.cons (.specOut w p.typed (g.read p.operand)) g)) := rfl

theorem pair_split {k : Nat} {C F : Frame} {a b : E} {r q : Role}
    (K : StockReadyAll.SourceTree k (⟨r,pos a⟩::⟨q,pos b⟩::F))
    (env : StockReadyAll.Env k C F) (u : StockReadyAll.Value k C (pos a))
    (v : StockReadyAll.Value k C (pos b)) :
    StockReadyAll.step (.play (.pair u v) (.split K env) (.nil (E.conj a b))) =
      .go (.exec K (.cons u (.cons v env))) := rfl

/-- The continuation contains its actual unmaterialized source occurrence
and typed capture; zero preparatory proof construction is built in. -/
structure AtSource (R : Root) (k : Nat) (C : Frame) where
  F : Frame
  h : Handle R k F
  captured : StockReadyAll.Env k C F

structure Running (R : Root) (k : Nat) (C : Frame) (site : Site) (tag : Nat) (F : Frame) where
  control : StockLazyLogicalExec.State R k site tag F
  env : StockReadyAll.Env k C F

inductive Action (R : Root) (k : Nat) (C : Frame) (site : Site) (tag : Nat) (F : Frame) where
  | body : AtSource R k C → Action R k C site tag F
  | go {h : Hop} : Running R k C site (tag+1) (Grow site tag F h) → Action R k C site tag F
  | held {h : Hop} : PaidHop k site tag F h →
    StockLazyLogicalExec.State R k site (tag+1) (Grow site tag F h) →
    StockReadyAll.Env k C F → Action R k C site tag F

def next {R : Root} {k : Nat} {C F : Frame} {site : Site} {tag : Nat}
    (x : Running R k C site tag F) : Action R k C site tag F :=
  match StockLazyLogicalExec.step x.control with
  | .atBody v => .body ⟨v.canonical,v.h,x.env.pull v.pull⟩
  | .advance p tail =>
    match extend p x.env with
    | .ready g => .go ⟨tail,g⟩
    | .needsApplication a => .held a tail x.env

def start {R : Root} {k : Nat} {C F : Frame} {u : Handle R k F} {w : Wanted}
    (r : Route R k F u w) (g : StockReadyAll.Env k C F) :
    Running R k C u.source.path 0 F :=
  ⟨StockLazyLogicalExec.state r,g⟩

theorem nextStable {R : Root} {k : Nat} {C F : Frame} {site : Site} {tag : Nat}
    (x : Running R k C site tag F) :
    match next x with
    | .body b => x.control.hops = [] ∧ b.h.source = x.control.body.h.source
    | .go j => j.control.hops.length+1 = x.control.hops.length ∧
      j.control.body.h.source = x.control.body.h.source
    | .held _ j _ => j.hops.length+1 = x.control.hops.length ∧
      j.body.h.source = x.control.body.h.source := by
  have p := StockLazyLogicalExec.progressExact x.control
  cases e : StockLazyLogicalExec.step x.control with
  | atBody v =>
    simpa only [next,e] using p
  | advance paid tail =>
    rw [e] at p
    cases i : extend paid x.env <;> simpa only [next,e,i] using p

/-- Returning to a selected body transports logical scope and actual
captured environment; no provider is invoked by the typed ordered pull. -/
def AtSource.install {R : Root} {k : Nat} {C : Frame}
    (b : AtSource R k C) (ready : StockReadyAll.SourceTree k b.F) : StockReadyAll.Cmd k C :=
  .exec ready b.captured

#print axioms nextStable
#print axioms notT_exec
#print axioms allT_exec
end StockLazyRouteEnv
