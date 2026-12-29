import SourceProofTransport.Lazy.StockLazyEigenCompile
import SourceProofTransport.Lazy.StockLazyUnifiedMode

set_option warningAsError true

namespace StockLazyReadyAllR
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal StockLazyLogicalPlan

structure Captured (R : Root) (k : Nat) (C F : Frame) (site : Site) where
  s : Nat
  n : Nat
  a : E
  role : Role
  family : StockLazyQuantRun.Family R k s n a F role
  port : Role
  selector : Read F port (neg (.all s a))
  old : StockReadyAll.Env k C F

/-- The identity lens is used solely to extract source metadata. Its
runtime type is never substituted for the supplied immutable Ready Env. -/
def prepare {R : Root} {k : Nat} {C F : Frame} {u : Handle R k F}
    (h : SealedHead R k F u) (g : StockReadyAll.Env k C F) :
    Option (Captured R k C F u.source.path) := do
  let built ← StockLazyEigenCompile.fromAllRHead h (StockLazyRun.Env.seed F)
  pure ⟨built.s,built.n,.arr built.G built.B,built.live.roles.sourceFocus,
    built.live.original.toFamily,built.live.owner,built.live.focus,g⟩

structure Scoped (R : Root) (k : Nat) (C : Frame) where
  old : Frame
  live : Frame
  code : StockLazyQuantRun.Recipe R k old
  overlay : StockScopeReady.Ren k
  map : StockScopeReady.mapFrame overlay old = live
  capture : StockReadyAll.Env k C live

def Scoped.eager {R : Root} {k : Nat} {C : Frame} (q : Scoped R k C)
    (o : StockLazyRun.Realization R k) : StockReadyAll.Cmd k C :=
  .exec (StockScopeReady.transport q.map (StockScopeReady.treeMap q.overlay (q.code.eager o))) q.capture

def specialize {R : Root} {k : Nat} {C F : Frame} {s n : Nat} {a t : E} {r : Role}
    (p : StockLazyQuantRun.Family R k s n a F r) (g : StockReadyAll.Env k C F)
    (ht : t.kind k [] = some (.obj s)) (v : StockReadyAll.Value k C (neg (E.plug t 0 a))) :
    Scoped R k C :=
  let b := StockScopeReady.Binding.actual n t ht
  ⟨_,_,p.code,[b],StockLazyQuantRun.familyRepaint b rfl rfl p.roof p.matrix,.cons v g⟩

theorem specialize_exact {R : Root} {k : Nat} {C F : Frame} {s n : Nat} {a t : E} {r : Role}
    (p : StockLazyQuantRun.Family R k s n a F r) (g : StockReadyAll.Env k C F)
    (ht : t.kind k [] = some (.obj s)) (v : StockReadyAll.Value k C (neg (E.plug t 0 a)))
    (o : StockLazyRun.Realization R k) :
    (specialize p g ht v).eager o =
      .exec (StockScopeReady.specialize (p.code.eager o) p.roof p.matrix ht) (.cons v g) := rfl

def fresh {R : Root} {k : Nat} {C F : Frame} {s n : Nat} {a : E} {r f : Role}
    (p : StockLazyQuantRun.Family R k s n a F r) (g : StockReadyAll.Env k C F)
    (_h : Read C f (neg (.all s a))) :
    Scoped R k (⟨StockReadyAll.newRole C f 0, neg (E.plug (.p s (bound (bracket C))) 0 a)⟩::C) :=
  let m := bound (bracket C)
  let row : Row := ⟨StockReadyAll.newRole C f 0,neg (E.plug (.p s m) 0 a)⟩
  let b := StockScopeReady.Binding.nominal k s n m
  ⟨_,_,p.code,[b],StockLazyQuantRun.familyRepaint b rfl rfl p.roof p.matrix,
    .cons (.neutral ⟨0,rfl⟩) (g.lift row)⟩

theorem fresh_exact {R : Root} {k : Nat} {C F : Frame} {s n : Nat} {a : E} {r f : Role}
    (p : StockLazyQuantRun.Family R k s n a F r) (g : StockReadyAll.Env k C F)
    (h : Read C f (neg (.all s a))) (o : StockLazyRun.Realization R k) :
    StockReadyAll.step (.play (.family p.roof p.matrix (p.code.eager o) g)
      (.neutral h) (.nil (E.all s a))) =
      .fresh s a (bound (bracket C)) (StockReadyAll.newRole C f 0)
        h (Nat.le_refl _) ((fresh p g h).eager o) := rfl

inductive Action (R : Root) (k : Nat) (C : Frame) where
  | application : Scoped R k C → Action R k C
  | openScope {r : Role} (s : Nat) (a : E) (h : Read C r (neg (.all s a))) :
      Scoped R k (⟨StockReadyAll.newRole C r 0, neg (E.plug (.p s (bound (bracket C))) 0 a)⟩::C) → Action R k C
  | held {F : Frame} {site : Site} : Captured R k C F site → Action R k C

/-- Does not require checking the rest of the Ready environment for
neutrality. The one actual compiler-selected argument chooses the rule. -/
def next {R : Root} {k : Nat} {C F : Frame} {site : Site}
    (x : Captured R k C F site) : Action R k C :=
  match x.old.read x.selector with
  | .neutral h => .openScope x.s x.a h (fresh x.family x.old h)
  | .request _ ht v => .application (specialize x.family x.old ht v)
  | _ => .held x

theorem sameOriginalApply {R : Root} {k : Nat} {C F : Frame} {s n : Nat} {a t : E} {r : Role}
    (p : StockLazyQuantRun.Family R k s n a F r) (g : StockReadyAll.Env k C F)
    (ht : t.kind k [] = some (.obj s)) (v : StockReadyAll.Value k C (neg (E.plug t 0 a))) :
    (specialize p g ht v).code.source = p.code.source :=
  rfl


namespace Smoke
def A : Fm := .eq .nat (.num .zero) (.num .zero)
def phi : Fm := .eq .nat (.num (.var 0)) (.num (.var 0))
def child : Pf := .allR .nat phi ⟨[A],[]⟩
  (.wkL A (.eqRefl .nat (.num (.var 0))))
def root : Root := ⟨Ctx.empty 2,.negR child⟩
def roof : Z3Source.Seq := ⟨[],[.neg A,.all .nat phi]⟩
def authored := rootHandle root roof rfl (by decide)
def high := StockLazyQuantRun.Smoke.high

def one {R : Root} {C : Frame} (j : StockLazyUnified.Cmd R 2 C) : Option (StockLazyUnified.Cmd R 2 C) :=
  match StockLazyUnifiedMode.next (by decide) j with
  | .go x => some x
  | _ => none

def cellCode {C : Frame} {m : Signed} : StockReadyAll.Value 2 C m → Nat
  | .posOut _ => 1
  | _ => 0

def roster {C F : Frame} : StockReadyAll.Env 2 C F → List Nat
  | .nil => []
  | .cons p q => cellCode p :: roster q

def observed : Option (Site × Nat × Option E × List Nat × Bool) := do
  let a ← one (.source authored ((StockReadyAll.Env.seed _).lift high))
  let b ← one a
  let z ← one b
  match z with
  | .source h g =>
    let t ← StockLazyLogicalPlan.prepare h
    let p ← prepare t g
    match next p with
    | .openScope _ _ focus c => some (c.code.path,focus.slot,c.overlay.head?.map (·.term),
       roster c.capture,(StockLazyUnifiedMode.narrow (R:=root) g).isNone)
    | _ => none
  | _ => none

/-- info: some ([0, 0], 2, some (RichGentzen.E.p 0 100), [0, 1, 0], true) -/
#guard_msgs in
#eval observed

end Smoke
#print axioms prepare
#print axioms specialize_exact
#print axioms fresh_exact
end StockLazyReadyAllR
