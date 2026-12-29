import SourceProofTransport.Lazy.StockLazyQuantRun

set_option warningAsError true

namespace StockLazyQuantGuardMacro

open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal
open StockLazyRun (Env Realization)
abbrev FullTree := StockIndexedCutTree.Full.ITree

/-- Authored source-side roles of the finite guard wrapper. Ambient
introduced slots are generated later by the actual v2 principal read. -/
structure Roles where
  sourceFocus : Role
  splitPair : Role
  guard : Role
  opposite : Role
  payload : Role

def K (g b : E) : E := .conj g (.neg b)
def S0 (r : Roles) (g b : E) (F : Frame) : Frame :=
  ⟨r.sourceFocus,neg (.neg (K g b))⟩::F
def S1 (r : Roles) (g b : E) (F : Frame) : Frame :=
  ⟨r.splitPair,pos (K g b)⟩::S0 r g b F
def S2 (r : Roles) (g b : E) (F : Frame) : Frame :=
  ⟨r.guard,pos g⟩::⟨r.opposite,pos (.neg b)⟩::S1 r g b F
def S3 (r : Roles) (g b : E) (F : Frame) : Frame :=
  ⟨r.payload,neg b⟩::S2 r g b F

def livePair (C : Frame) (f : Role) (g b : E) : Row :=
  ⟨StockReadyAll.newRole C f 0,pos (K g b)⟩
def liveGuard (C : Frame) (f : Role) (g b : E) : Row :=
  ⟨StockReadyAll.newRole (livePair C f g b::C) (livePair C f g b).role 0,pos g⟩
def liveOpposite (C : Frame) (f : Role) (g b : E) : Row :=
  ⟨StockReadyAll.newRole (livePair C f g b::C) (livePair C f g b).role 1,pos (.neg b)⟩
def ambient (C : Frame) (f : Role) (g b : E) : Frame :=
  liveGuard C f g b::liveOpposite C f g b::livePair C f g b::C

/-- A continuation has a latent source View and the actual parent capture.
It records the ambient role of the opened implication rather than
providing evidence for a different same-shaped receiver. -/
structure Plan (R : Root) (k : Nat) (C F : Frame) (f : Role) (g b : E) (r : Roles) where
  focus : Read C f (neg (.neg (K g b)))
  captured : Env R k C F
  body : ScopedView R k (S3 r g b F)

structure Boundary (R : Root) (k : Nat) (C F : Frame) (f : Role) (g b : E) (r : Roles) where
  body : ScopedView R k (S3 r g b F)
  capture : Env R k (ambient C f g b) F
  focus : Read (ambient C f g b) f (neg (.neg (K g b)))
  pair : Read (ambient C f g b) (livePair C f g b).role (pos (K g b))
  guard : Read (ambient C f g b) (liveGuard C f g b).role (pos g)
  opposite : Read (ambient C f g b) (liveOpposite C f g b).role (pos (.neg b))

def lift3 {C : Frame} {f : Role} {g b : E} {s : Signed} {x : Role}
    (h : Read C x s) : Read (ambient C f g b) x s :=
  StockReadyMath.liftRead
    (StockReadyMath.liftRead (StockReadyMath.liftRead h (livePair C f g b)) (liveOpposite C f g b))
    (liveGuard C f g b)

def run {R : Root} {k : Nat} {C F : Frame} {f : Role} {g b : E} {r : Roles}
    (p : Plan R k C F f g b r) : Boundary R k C F f g b r :=
  ⟨p.body,((p.captured.lift (livePair C f g b)).lift (liveOpposite C f g b)).lift (liveGuard C f g b),
    lift3 p.focus,⟨2,rfl⟩,⟨0,rfl⟩,⟨1,rfl⟩⟩

theorem runKeeps {R : Root} {k : Nat} {C F : Frame} {f : Role} {g b : E} {r : Roles}
    (p : Plan R k C F f g b r) :
    (run p).body = p.body ∧ (run p).focus.slot = p.focus.slot+3 ∧
    (run p).guard.slot = 0 ∧ (run p).opposite.slot = 1 :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- The new negative child slot is a negOut of the actual introduced
positive opposite slot. It is never replaced by a fresh neutral Read. -/
def Boundary.eagerEnv {R : Root} {k : Nat} {C F : Frame} {f : Role} {g b : E} {r : Roles}
    (z : Boundary R k C F f g b r) (o : Realization R k) :
    StockReadyAll.Env k (ambient C f g b) (S3 r g b F) :=
  .cons (.negOut (.neutral z.opposite)) (.cons (.neutral z.guard)
    (.cons (.neutral z.opposite) (.cons (.posOut (.neutral z.focus))
      (.cons (.neutral z.focus) (z.capture.eager o)))))

section Trace
variable {k : Nat} {C F : Frame} {f : Role} {g b : E} {r : Roles}

def partT (p : FullTree k (S3 r g b F)) : FullTree k (S2 r g b F) :=
  .notT b r.payload ⟨1,rfl⟩ p

def partA (p : FullTree k (S3 r g b F)) : FullTree k (S1 r g b F) :=
  .andT g (.neg b) r.guard r.opposite ⟨0,rfl⟩ (partT p)

def entered (e : StockReadyAll.Env k C F) (h : Read C f (neg (.neg (K g b)))) :
    StockReadyAll.Env k C (S0 r g b F) :=
  .cons (.neutral h) e

def withPair (e : StockReadyAll.Env k C F) (h : Read C f (neg (.neg (K g b)))) :
    StockReadyAll.Env k C (S1 r g b F) :=
  .cons (.posOut (.neutral h)) (entered e h)

def midSplit (p : FullTree k (S3 r g b F)) (e : StockReadyAll.Env k C F)
    (h : Read C f (neg (.neg (K g b)))) : StockReadyAll.Value k C (neg (K g b)) :=
  .split (partT p) (withPair e h)

def pairRowCmd (p : FullTree k (S3 r g b F)) (e : StockReadyAll.Env k C F)
    (h : Read C f (neg (.neg (K g b)))) : StockReadyAll.Cmd k (livePair C f g b::C) :=
  .play (.neutral ⟨0,rfl⟩)
    ((StockReadyAll.Value.castN (.nil (K g b)) (midSplit p e h)).lift (livePair C f g b))
    (.nil (K g b))

def withAnd (e : StockReadyAll.Env k C F) (h : Read C f (neg (.neg (K g b)))) :
    StockReadyAll.Env k (ambient C f g b) (S2 r g b F) :=
  .cons (.neutral ⟨0,rfl⟩) (.cons (.neutral ⟨1,rfl⟩)
    (((withPair e h).lift (livePair C f g b)).lift (liveOpposite C f g b) |>.lift (liveGuard C f g b)))

theorem firstNotF (p : FullTree k (S3 r g b F)) (e : StockReadyAll.Env k C F)
    (h : Read C f (neg (.neg (K g b)))) :
    StockReadyAll.step (.exec (.notF (K g b) r.splitPair ⟨0,rfl⟩ (partA p)) (entered e h)) =
      .go (.exec (partA p) (withPair e h)) := rfl

theorem beforeSplit (p : FullTree k (S3 r g b F)) (e : StockReadyAll.Env k C F)
    (h : Read C f (neg (.neg (K g b)))) :
    StockReadyAll.step (.exec (partA p) (withPair e h)) =
      .go (.play (.posOut (.neutral h)) (midSplit p e h) (.nil (K g b))) := rfl

theorem passPositiveOut (p : FullTree k (S3 r g b F)) (e : StockReadyAll.Env k C F)
    (h : Read C f (neg (.neg (K g b)))) :
    StockReadyAll.step (.play (.posOut (.neutral h)) (midSplit p e h) (.nil (K g b))) =
      .go (.play (.deny (.castN (.nil (K g b)) (midSplit p e h))) (.neutral h) (.nil (E.neg (K g b)))) := rfl

theorem openHeldNotF (p : FullTree k (S3 r g b F)) (e : StockReadyAll.Env k C F)
    (h : Read C f (neg (.neg (K g b)))) :
    StockReadyAll.step (.play (.deny (.castN (.nil (K g b)) (midSplit p e h))) (.neutral h)
      (.nil (E.neg (K g b)))) =
      .notF (K g b) (livePair C f g b).role h (pairRowCmd p e h) := rfl

theorem openHeldAndT (p : FullTree k (S3 r g b F)) (e : StockReadyAll.Env k C F)
    (h : Read C f (neg (.neg (K g b)))) :
    StockReadyAll.step (pairRowCmd p e h) =
      .andT g (.neg b) (liveGuard C f g b).role (liveOpposite C f g b).role
        ⟨0,rfl⟩ (.exec (partT p) (withAnd e h)) := rfl

theorem checkedBodyEntry {R : Root} (p : Plan R k C F f g b r) (o : Realization R k)
    (body : FullTree k (S3 r g b F)) :
    StockReadyAll.step (.exec (partT body) (withAnd (p.captured.eager o) p.focus)) =
      .go (.exec body ((run p).eagerEnv o)) := by
  change StockReadyAll.Action.go (.exec body (.cons (.negOut (.neutral ⟨1,rfl⟩)) (withAnd (p.captured.eager o) p.focus))) =
    StockReadyAll.Action.go (.exec body ((run p).eagerEnv o))
  simp only [withAnd,withPair,entered,Boundary.eagerEnv,run,StockReadyAll.Env.lift,
    StockReadyAll.Value.lift,lift3]
  let x := livePair C f g b
  let y := liveOpposite C f g b
  let z := liveGuard C f g b
  have cap : (((p.captured.lift x).lift y).lift z).eager o =
      (((p.captured.eager o).lift x).lift y).lift z := by
    rw [StockLazyRun.Env.eager_lift o ((p.captured.lift x).lift y) z,
      StockLazyRun.Env.eager_lift o (p.captured.lift x) y,
      StockLazyRun.Env.eager_lift o p.captured x]
  let assembled : StockReadyAll.Env k (ambient C f g b) F → StockReadyAll.Action k (ambient C f g b) :=
    fun t => .go (.exec body (.cons (.negOut (.neutral ⟨1,rfl⟩))
      (.cons (.neutral ⟨0,rfl⟩) (.cons (.neutral ⟨1,rfl⟩)
        (.cons (.posOut (.neutral (lift3 p.focus))) (.cons (.neutral (lift3 p.focus)) t))))))
  exact congrArg assembled cap.symm

end Trace
#print axioms firstNotF
#print axioms openHeldAndT
#print axioms checkedBodyEntry

end StockLazyQuantGuardMacro
namespace StockLazyQuantGuardMacro
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal
open StockLazyRun (Realization)

inductive Phase {R : Root} {k : Nat} {C F : Frame} {f : Role} {g b : E} {r : Roles}
    (p : Plan R k C F f g b r) : Nat → Frame → Type where
  | entered : Phase p 0 C
  | pairView : Phase p 1 C
  | splitHeld : Phase p 2 C
  | denyHeld : Phase p 3 C
  | pairOpened : Phase p 4 (livePair C f g b::C)
  | fieldsOpened : Phase p 5 (ambient C f g b)
  | childHeld : Boundary R k C F f g b r → Phase p 6 (ambient C f g b)

inductive Pulse (C : Frame) : Frame → Type where
  | localMove : Pulse C C
  | notF {f : Role} (a : E) (x : Role) :
      Read C f (neg (.neg a)) → Pulse C (⟨x,pos a⟩::C)
  | andT {f : Role} (a b : E) (x y : Role) :
      Read C f (pos (.conj a b)) → Pulse C (⟨x,pos a⟩::⟨y,pos b⟩::C)

def Pulse.eager {k : Nat} {C D : Frame} (a : Pulse C D)
    (next : StockReadyAll.Cmd k D) : StockReadyAll.Action k C :=
  match a with
  | .localMove => .go next
  | .notF a x focus => .notF a x focus next
  | .andT a b x y focus => .andT a b x y focus next

/-- Actual typed local phase machine. Its inputs/results have no loaded
proof tree, evaluation callback or function supplying a material body. -/
def advance {R : Root} {k : Nat} {C F : Frame} {f : Role} {g b : E} {r : Roles}
    {p : Plan R k C F f g b r} {i : Nat} {D : Frame} :
    Phase p i D → Option ((U : Frame) × Pulse D U × Phase p (i+1) U)
  | .entered => some ⟨C,.localMove,.pairView⟩
  | .pairView => some ⟨C,.localMove,.splitHeld⟩
  | .splitHeld => some ⟨C,.localMove,.denyHeld⟩
  | .denyHeld => some ⟨_,.notF (K g b) (livePair C f g b).role p.focus,.pairOpened⟩
  | .pairOpened => some ⟨_,.andT g (.neg b) (liveGuard C f g b).role (liveOpposite C f g b).role
      ⟨0,rfl⟩,.fieldsOpened⟩
  | .fieldsOpened => some ⟨_,.localMove,.childHeld (run p)⟩
  | .childHeld _ => none

def Plan.eagerBody {R : Root} {k : Nat} {C F : Frame} {f : Role} {g b : E} {r : Roles}
    (p : Plan R k C F f g b r) (o : Realization R k) : FullTree k (S3 r g b F) :=
  StockIndexedCutTree.Full.Graft.LazyView.install p.body (o p.body.original.h)

def Phase.eager {R : Root} {k : Nat} {C F : Frame} {f : Role} {g b : E} {r : Roles}
    {p : Plan R k C F f g b r} {i : Nat} {D : Frame} (o : Realization R k) :
    Phase p i D → StockReadyAll.Cmd k D
  | .entered => .exec (.notF (K g b) r.splitPair ⟨0,rfl⟩ (partA (p.eagerBody o)))
      (StockLazyQuantGuardMacro.entered (p.captured.eager o) p.focus)
  | .pairView => .exec (partA (p.eagerBody o)) (withPair (p.captured.eager o) p.focus)
  | .splitHeld => .play (.posOut (.neutral p.focus))
      (midSplit (p.eagerBody o) (p.captured.eager o) p.focus) (.nil (K g b))
  | .denyHeld => .play (.deny (.castN (.nil (K g b)) (midSplit (p.eagerBody o) (p.captured.eager o) p.focus)))
      (.neutral p.focus) (.nil (E.neg (K g b)))
  | .pairOpened => pairRowCmd (p.eagerBody o) (p.captured.eager o) p.focus
  | .fieldsOpened => .exec (partT (p.eagerBody o)) (withAnd (p.captured.eager o) p.focus)
  | .childHeld z => .exec (p.eagerBody o) (z.eagerEnv o)

theorem advance_eager {R : Root} {k : Nat} {C F : Frame} {f : Role} {g b : E} {r : Roles}
    {p : Plan R k C F f g b r} {i : Nat} {D U : Frame} (o : Realization R k)
    (x : Phase p i D) (pulse : Pulse D U) (y : Phase p (i+1) U)
    (edge : advance x = some ⟨U,pulse,y⟩) :
    StockReadyAll.step (x.eager o) = pulse.eager (y.eager o) := by
  cases x with
  | entered =>
    cases Option.some.inj edge
    exact firstNotF (p.eagerBody o) (p.captured.eager o) p.focus
  | pairView =>
    cases Option.some.inj edge
    exact beforeSplit (p.eagerBody o) (p.captured.eager o) p.focus
  | splitHeld =>
    cases Option.some.inj edge
    exact passPositiveOut (p.eagerBody o) (p.captured.eager o) p.focus
  | denyHeld =>
    cases Option.some.inj edge
    exact openHeldNotF (p.eagerBody o) (p.captured.eager o) p.focus
  | pairOpened =>
    cases Option.some.inj edge
    exact openHeldAndT (p.eagerBody o) (p.captured.eager o) p.focus
  | fieldsOpened =>
    cases Option.some.inj edge
    exact checkedBodyEntry p o (p.eagerBody o)
  | childHeld _ => cases edge

#print axioms advance_eager
end StockLazyQuantGuardMacro
namespace StockLazyQuantGuardMacro
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal
open StockLazyRun (Env)
open StockLazyQuantRun (Family Recipe FreshAction)

def inst (s n : Nat) (a : E) : E := E.plug (.p s n) 0 a

/-- The actual source compiler may keep the authored body behind a View
in its precise pre-rebase telescope; the AllR prefix needs only these
three logical shells plus that unopened descriptor. -/
structure GuardFamily (R : Root) (k s n : Nat) (G B : E) (F : Frame) (r : Roles) where
  roof : bound (bracket F) ≤ n
  bodyRoof : (E.arr G B).roof ≤ n
  body : View R k (S3 r (inst s n G) (inst s n B) F)

def GuardFamily.toFamily {R : Root} {k s n : Nat} {G B : E} {F : Frame} {r : Roles}
    (u : GuardFamily R k s n G B F r) : Family R k s n (E.arr G B) F r.sourceFocus :=
  ⟨u.roof,u.bodyRoof,
    .notF (K (inst s n G) (inst s n B)) r.splitPair ⟨0,rfl⟩
      (.andT (inst s n G) (.neg (inst s n B)) r.guard r.opposite ⟨0,rfl⟩
        (.notT (inst s n B) r.payload ⟨1,rfl⟩ (.view u.body)))⟩

private theorem mapCons {k : Nat} (e : StockScopeReady.Ren k) (x : Row) (xs : Frame) :
    StockScopeReady.mapFrame e (x::xs) = StockScopeReady.mapRow e x :: StockScopeReady.mapFrame e xs :=
  rfl

theorem guardFramePaint {k s n m : Nat} {G B : E} {F : Frame} {r : Roles}
    (roof : bound (bracket F) ≤ n) (bodyRoof : (E.arr G B).roof ≤ n) :
    StockScopeReady.mapFrame [StockScopeReady.Binding.nominal k s n m]
      (S3 r (inst s n G) (inst s n B) F) = S3 r (inst s m G) (inst s m B) F := by
  let e := StockScopeReady.Binding.nominal k s n m
  have both : max G.roof B.roof ≤ n := bodyRoof
  have hg : G.roof ≤ n := Nat.le_trans (Nat.le_max_left _ _) both
  have hb : B.roof ≤ n := Nat.le_trans (Nat.le_max_right _ _) both
  have hG : paint (StockScopeReady.lookup [e]) (inst s n G) = inst s m G :=
    (StockScopeReady.paintBorn [] e G hg).trans (by rw [StockScopeReady.paint_empty]; rfl)
  have hB : paint (StockScopeReady.lookup [e]) (inst s n B) = inst s m B :=
    (StockScopeReady.paintBorn [] e B hb).trans (by rw [StockScopeReady.paint_empty]; rfl)
  have hF : StockScopeReady.mapFrame [e] F = F :=
    (StockScopeReady.map_unchanged e [] F roof).trans (StockScopeReady.frame_empty F)
  change StockScopeReady.mapFrame [e] (S3 r (inst s n G) (inst s n B) F) = _
  simp only [S0,S1,S2,S3,K,mapCons,StockScopeReady.mapRow,StockScopeReady.mapSign,
    paint,hG,hB,hF]

/-- Start the local guard machine from the same actual scoped Fresh
activation: the scope row at slot zero is already present, and all
older captures are lifted, not reconstructed from a signed formula. -/
def GuardFamily.afterFresh {R : Root} {k s n : Nat} {C F : Frame} {G B : E} {r : Roles} {f : Role}
    (u : GuardFamily R k s n G B F r) (held : Env R k C F)
    (_focus : Read C f (neg (.all s (E.arr G B)))) :
    let m := bound (bracket C)
    let x := StockReadyAll.newRole C f 0
    let row : Row := ⟨x,neg (E.plug (.p s m) 0 (E.arr G B))⟩
    Plan R k (row::C) F x (inst s m G) (inst s m B) r :=
  let m := bound (bracket C)
  let x := StockReadyAll.newRole C f 0
  let row : Row := ⟨x,neg (E.plug (.p s m) 0 (E.arr G B))⟩
  ⟨⟨0,rfl⟩,held.lift row,⟨_,u.body,[StockScopeReady.Binding.nominal k s n m],
    guardFramePaint u.roof u.bodyRoof⟩⟩

theorem GuardFamily.sameFreshSource {R : Root} {k s n : Nat} {C F : Frame} {G B : E} {r : Roles} {f : Role}
    (u : GuardFamily R k s n G B F r) (held : Env R k C F)
    (focus : Read C f (neg (.all s (E.arr G B)))) :
    (StockLazyQuantRun.fresh u.toFamily held focus).child.code.source =
      ⟨(u.afterFresh held focus).body.original.canonical,(u.afterFresh held focus).body.original.h⟩ ∧
    (StockLazyQuantRun.fresh u.toFamily held focus).child.overlay =
      (u.afterFresh held focus).body.overlay :=
  ⟨rfl,rfl⟩

/- Concrete authored source and the actual high ambient from the checked
Quant module; no fabricated replacement subtree or reopened request. -/
namespace Smoke
open StockLazyQuantRun.Smoke

def sourceRoles : Roles :=
  ⟨localRole,markAnd,markGuard,markNegative,markBody⟩

def original : GuardFamily launch 2 0 old (StockNominalShells.G0 .nat) matrix F sourceRoles :=
  ⟨Nat.le_refl _,by decide,bodyView⟩

def opened := original.afterFresh ((Env.seed F).lift high) (f:=q) ⟨1,rfl⟩
def finalBoundary := run opened

theorem trueGuardToBody :
    finalBoundary.body.original.h.source.path = [0] ∧
    finalBoundary.body.original.h.source.cursor.targetPath = [0,0,0,0,0] ∧
    opened.focus.slot = 0 ∧ finalBoundary.focus.slot = 3 ∧
    finalBoundary.guard.slot = 0 ∧ finalBoundary.opposite.slot = 1 ∧
    finalBoundary.body.overlay.head?.map (·.term) = some (.p 0 100) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fromExactFresh :
    (StockLazyQuantRun.fresh (original.toFamily) ((Env.seed F).lift high) (f:=q) ⟨1,rfl⟩).child.code.source =
      ⟨finalBoundary.body.original.canonical,finalBoundary.body.original.h⟩ :=
  rfl

end Smoke
end StockLazyQuantGuardMacro
namespace StockLazyQuantGuardMacro
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyRun (Env Realization)
open StockScopeReady (Binding Ren transport treeMap mapFrame)

def wrap {k : Nat} {F : Frame} {g b : E} {r : Roles} (p : FullTree k (S3 r g b F)) :
    FullTree k (S0 r g b F) :=
  .notF (K g b) r.splitPair ⟨0,rfl⟩ (partA p)

theorem mapWrap {k : Nat} {F : Frame} {g b : E} {r : Roles} (rho : Ren k)
    (p : FullTree k (S3 r g b F)) :
    treeMap rho (wrap p) =
      wrap (F:=mapFrame rho F) (g:=paint (StockScopeReady.lookup rho) g)
        (b:=paint (StockScopeReady.lookup rho) b) (treeMap rho p) := rfl

theorem wrapAcross {k : Nat} {F D : Frame} {g b G B : E} {r : Roles}
    (eg : g = G) (eb : b = B) (ef : F = D) (p : FullTree k (S3 r g b F)) :
    transport (C:=S0 r g b F) (D:=S0 r G B D) (by rw [eg,eb,ef]) (wrap p) =
      wrap (transport (C:=S3 r g b F) (D:=S3 r G B D) (by rw [eg,eb,ef]) p) := by
  cases eg
  cases eb
  cases ef
  rfl

/-- Exact readback synchronization, not just equality of body paths:
the actual child returned by the v2-equivalent Fresh is the eager
projection of the first lazy guard phase. The body realization is
used only in the comparison. -/
theorem GuardFamily.entered_eager {R : Root} {k s n : Nat} {C F : Frame} {G B : E} {r : Roles} {f : Role}
    (u : GuardFamily R k s n G B F r) (held : Env R k C F)
    (focus : Read C f (neg (.all s (E.arr G B)))) (o : Realization R k) :
    (StockLazyQuantRun.fresh u.toFamily held focus).child.eager o =
      (Phase.entered (p:=u.afterFresh held focus)).eager o := by
  let m := bound (bracket C)
  let x := StockReadyAll.newRole C f 0
  let row : Row := ⟨x,neg (E.plug (.p s m) 0 (E.arr G B))⟩
  let rho : Ren k := [Binding.nominal k s n m]
  let v := u.body
  let origin := v.plug (o v.h)
  have rwBody : max G.roof B.roof ≤ n := u.bodyRoof
  have hg : G.roof ≤ n := Nat.le_trans (Nat.le_max_left _ _) rwBody
  have hb : B.roof ≤ n := Nat.le_trans (Nat.le_max_right _ _) rwBody
  have hG : paint (StockScopeReady.lookup rho) (inst s n G) = inst s m G :=
    (StockScopeReady.paintBorn [] (Binding.nominal k s n m) G hg).trans
      (by rw [StockScopeReady.paint_empty]; rfl)
  have hB : paint (StockScopeReady.lookup rho) (inst s n B) = inst s m B :=
    (StockScopeReady.paintBorn [] (Binding.nominal k s n m) B hb).trans
      (by rw [StockScopeReady.paint_empty]; rfl)
  have hF : mapFrame rho F = F :=
    (StockScopeReady.map_unchanged (Binding.nominal k s n m) [] F u.roof).trans
      (StockScopeReady.frame_empty F)
  let d := u.afterFresh held focus
  have set : StockIndexedCutTree.Full.Graft.LazyView.install d.body (o v.h) =
      transport (guardFramePaint (m:=m) u.roof u.bodyRoof) (treeMap rho origin) :=
    StockIndexedCutTree.Full.Graft.LazyView.install_normalized_shell d.body (o v.h)
  have oldMap :
      transport (StockLazyQuantRun.familyRepaint (Binding.nominal k s n m) rfl rfl u.roof u.bodyRoof)
        (treeMap rho (wrap origin)) =
        wrap (transport (guardFramePaint (m:=m) u.roof u.bodyRoof) (treeMap rho origin)) := by
    exact wrapAcross hG hB hF (treeMap rho origin)
  let eagerEnv : StockReadyAll.Env k (row::C) (S0 r (inst s m G) (inst s m B) F) :=
    entered ((held.lift row).eager o) ⟨0,rfl⟩
  have finish := oldMap.trans (congrArg wrap set.symm)
  change StockReadyAll.Cmd.exec _ eagerEnv = StockReadyAll.Cmd.exec _ eagerEnv
  exact congrArg (fun t => StockReadyAll.Cmd.exec t eagerEnv) finish

#print axioms GuardFamily.entered_eager
end StockLazyQuantGuardMacro
