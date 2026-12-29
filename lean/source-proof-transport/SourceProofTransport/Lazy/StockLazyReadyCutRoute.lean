import SourceProofTransport.Lazy.StockLazyReadyCut
import SourceProofTransport.Lazy.StockLazyTerminal
import SourceProofTransport.Lazy.StockLazyModeFoil

set_option warningAsError true

namespace StockLazyReadyCutRoute
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal StockLazyLogicalPlan StockLazyReadyCut

structure At (R : Root) (k : Nat) (C : Frame) where
  F : Frame
  h : Handle R k F
  env : StockLazyReadyCut.Env R k C F

def RightPending.enter {R : Root} {k : Nat} {C F : Frame} (p : RightPending R k C F) :
    At R k C := ⟨p.right.canonical,p.right.h,p.enterRight⟩

def ThinRoute {R : Root} {k : Nat} {C F : Frame} {u : Handle R k F}
    {w : StockCanonicalArc.Wanted} (r : Route R k F u w)
    (old : StockLazyReadyCut.Env R k C F) (empty : w.reads = []) : At R k C :=
  let trace : Walk k u.source.path 0 F [] r.roof := empty ▸ r.trace
  let eq : F = r.roof := StockLazyEigenCompile.endFrame_exact trace
  let moved : StockLazyReadyCut.Env R k C r.roof := eq ▸ old
  ⟨r.view.canonical,r.view.h,moved.pull r.view.pull⟩

inductive Action (R : Root) (k : Nat) (C : Frame) where
  | go : At R k C → Action R k C
  | ready : StockReadyAll.Cmd k C → Action R k C
  | forced : StockLazyRouteEnv.AtSource R k C → Action R k C
  | hold : At R k C → Action R k C

def applyOwned {R : Root} {k : Nat} {C : Frame} {a : E}
    (v : Slot R k C (pos a)) (q : StockReadyAll.Value k C (neg a))
    (old : At R k C) : Action R k C :=
  match v with
  | .ready p => .ready (.play p q (.nil a))
  | .loan L g =>
    match force (.loan L g) q with
    | some b => .forced b
    | none => .hold old

def next {R : Root} {k : Nat} {C : Frame} (x : At R k C) : Action R k C :=
  match StockLazyTerminal.prepare x.h with
  | some (.ident _ _ p q _) =>
    match x.env.read q with
    | .ready n => applyOwned (x.env.read p) n x
  | some (.bot _ p) => applyOwned (x.env.read p) .stop x
  | none =>
    match prepare x.h with
    | some h =>
      match h.suspended.choose 0 with
      | some ⟨w,r⟩ =>
        if e : w.reads = [] then .go (ThinRoute r x.env e) else .hold x
      | none => .hold x
    | none => .hold x

/-- Certifies a direct unchanged old Ready capture for a source that
does not use its deferred input; there is no proof-only donor bypass. -/
def readySlot {R : Root} {k : Nat} {C : Frame} {m : Signed} :
    Slot R k C m → Option (StockReadyAll.Value k C m)
  | .ready p => some p
  | .loan .. => none

theorem eagerReadySlot {R : Root} {k : Nat} {C : Frame} {m : Signed}
    (x : Slot R k C m) (y : StockReadyAll.Value k C m) (o : StockLazyRun.Realization R k)
    (h : readySlot x = some y) : x.eager o = y := by
  cases x with
  | ready q => exact Option.some.inj h
  | loan L g => simp [readySlot] at h

def toReady {R : Root} {k : Nat} {C F : Frame}
    (x : StockLazyReadyCut.Env R k C F) : Option (StockReadyAll.Env k C F) :=
  match x with
  | .nil => some .nil
  | .cons p g => do
    let v ← readySlot p
    let t ← toReady g
    pure (.cons v t)

theorem toReadyExact {R : Root} {k : Nat} {C F : Frame}
    (x : StockLazyReadyCut.Env R k C F) (y : StockReadyAll.Env k C F)
    (o : StockLazyRun.Realization R k) (real : toReady x = some y) : x.eager o = y := by
  cases x with
  | nil => exact Option.some.inj real
  | @cons _ row a g =>
    cases q : readySlot a with
    | none => simp [toReady,q] at real
    | some v =>
      cases e : toReady g with
      | none => simp [toReady,q,e] at real
      | some out =>
        have target : StockReadyAll.Env.cons (r:=row) v out = y := by
          simpa [toReady,q,e] using real
        change StockReadyAll.Env.cons (r:=row) (a.eager o) (g.eager o) = y
        rw [eagerReadySlot a v o q,toReadyExact g out o e]
        exact target
termination_by structural x

namespace Smoke
open StockLazyLogicalPlan.Smoke

def inner (forceLeft : Bool) : Pf :=
  .cut A (.wkR A idA)
    (if forceLeft then .unfocusL 1 (.wkL A idA) else .wkL A idA)

def root (forceLeft : Bool) : Root := ⟨base,.negR (inner forceLeft)⟩
def header : Z3Source.Seq := ⟨[],[.neg A,A]⟩
def authored (f : Bool) := rootHandle (root f) header (by cases f <;> rfl) (by cases f <;> decide)
def one {R : Root} {C : Frame} (j : StockLazyUnified.Cmd R 2 C) :
    Option (StockLazyUnified.Cmd R 2 C) :=
  match StockLazyUnifiedMode.next (by decide) j with
  | .go x => some x
  | _ => none

def slotClass {R : Root} {C : Frame} {m : Signed} : Slot R 2 C m → Nat
  | .ready (.posOut _) => 1
  | .ready _ => 0
  | .loan .. => 2

def captureClass {R : Root} {C F : Frame} : StockLazyReadyCut.Env R 2 C F → List Nat
  | .nil => []
  | .cons p g => slotClass p :: captureClass g

def crossed (f : Bool) : Option (At (root f) 2 (canonicalRoot (root f) header)) := do
  let x ← one (.source (authored f) (StockReadyAll.Env.seed _))
  let y ← one x
  let z ← one y
  match z with
  | .source h e =>
    let p ← StockLazyReadyCut.fromSource h (by decide) e
    pure (RightPending.enter p)
  | _ => none

def structural {R : Root} {C : Frame} (x : At R 2 C) : Option (At R 2 C) :=
  match next x with
  | .go y => some y
  | _ => none

def originalOrder (f : Bool) : Option (Site × List Nat) := do
  let x ← crossed f
  pure (x.h.source.path,captureClass x.env)

def ignores : Option (Site × Bool) := do
  let x ← crossed false
  let y ← structural x
  let de := (toReady y.env).isSome
  match next y with
  | .ready _ => some (y.h.source.path,de)
  | _ => none

def takes : Option (Site × Site × List Nat) := do
  let x ← crossed true
  let y ← structural x
  let z ← structural y
  match next z with
  | .forced q => some (z.h.source.path,q.h.source.path,captureClass z.env)
  | _ => none

/-- info: some ([0, 1], [0, 0, 2, 1, 0]) -/
#guard_msgs in
#eval originalOrder false

/-- info: some ([0, 1, 0], true) -/
#guard_msgs in
#eval ignores

/-- info: some ([0, 1, 0, 0], [0, 0], [0, 0, 2, 0]) -/
#guard_msgs in
#eval takes

end Smoke
#print axioms toReadyExact
end StockLazyReadyCutRoute
