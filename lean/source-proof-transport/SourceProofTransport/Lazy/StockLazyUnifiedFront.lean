import SourceProofTransport.Lazy.StockLazyUnifiedScope
import SourceProofTransport.Lazy.StockLazyUnifiedRefine
import SourceProofTransport.Lazy.StockLazyStructuralRun
import SourceProofTransport.Lazy.StockLazyQuantRun
import SourceProofTransport.Lazy.StockLazyTerminal
import SourceProofTransport.Lazy.StockLazyRouteEnv

set_option warningAsError true

namespace StockLazyUnifiedFront
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle Leaf HeadCache Shell)
open StockLazyUnifiedCell StockLazyUnifiedCommand
open StockLazyUnifiedPlay (ScopeOps Action)
open StockLazyLogicalPlan (Walk PaidHop SealedHead GuardAperture makeRows)
open StockCanonicalArc (Op Hop Wanted)
open StockScopeReady (Ren Binding mapFrame mapSign)

inductive Mount (k : Nat) : Frame → Frame → Type where
  | named (F : Frame) : Mount k F F
  | paint (R : Ren k) {F D : Frame} : Mount k F D → Mount k F (mapFrame R D)
  | cast {F D P : Frame} : D = P → Mount k F D → Mount k F P

inductive Sleeve (k : Nat) : Frame → Frame → Type where
  | notT {F : Frame} {r : Role} (a : E) (x : Role) : Read F r (pos (.neg a)) →
      Sleeve k F (⟨x,neg a⟩::F)
  | notF {F : Frame} {r : Role} (a : E) (x : Role) : Read F r (neg (.neg a)) →
      Sleeve k F (⟨x,pos a⟩::F)
  | andT {F : Frame} {r : Role} (a b : E) (x y : Role) : Read F r (pos (.conj a b)) →
      Sleeve k F (⟨x,pos a⟩::⟨y,pos b⟩::F)
  | fresh {F : Frame} {r : Role} (s : Nat) (a : E) (n : Nat) (x : Role) :
      Read F r (neg (.all s a)) → bound (bracket F) ≤ n →
      Sleeve k F (⟨x,neg (E.plug (.p s n) 0 a)⟩::F)
  | allT {F : Frame} {r : Role} (s : Nat) (a t : E) (x : Role) :
      Read F r (pos (.all s a)) → t.kind k [] = some (.obj s) →
      Sleeve k F (⟨x,pos (E.plug t 0 a)⟩::F)

def Sleeve.instruction {A : Frame → Type} {k : Nat} {F D : Frame} (s : Sleeve k F D) (p : A D) :
    Instr A k F :=
  match s with
  | .notT a x h => .notT a x h p
  | .notF a x h => .notF a x h p
  | .andT a b x y h => .andT a b x y h p
  | .fresh m a n x h w => .fresh m a n x h w p
  | .allT m a t x h w => .allT m a t x h w p

def Sleeve.tree {k : Nat} {F D : Frame} (s : Sleeve k F D) (p : StockReadyAll.SourceTree k D) :
    StockReadyAll.SourceTree k F :=
  (s.instruction p).picture id

structure Guard (R : Root) (k : Nat) (D : Frame) where
  F : Frame
  owner : Handle R k F
  sealed : SealedHead R k F owner
  aperture : GuardAperture R k F owner sealed
  live : aperture.D = D

inductive Code (R : Root) (k : Nat) : Frame → Type where
  | authored {F : Frame} : Handle R k F → Code R k F
  | view {F : Frame} : StockLazyShellLocal.View R k F → Code R k F
  | recipe {F : Frame} : StockLazyQuantRun.Recipe R k F → Code R k F
  | sleeve {F D : Frame} : Sleeve k F D → Code R k D → Code R k F
  | fork {F : Frame} {r : Role} (a b : E) (l m : Role) : Read F r (neg (.conj a b)) →
      Code R k (⟨l,neg a⟩::F) → Code R k (⟨m,neg b⟩::F) → Code R k F
  | guard {F : Frame} : Guard R k F → Code R k F
  | ready {F : Frame} : StockReadyAll.SourceTree k F → Code R k F
  | paint (B : Ren k) {F : Frame} : Code R k F → Code R k (mapFrame B F)
  | cast {F D : Frame} : F = D → Code R k F → Code R k D

def Mount.install {R : Root} {k : Nat} {F D : Frame} (m : Mount k F D) (p : Code R k F) : Code R k D :=
  match m with
  | .named _ => p
  | .paint ρ m => .paint ρ (m.install p)
  | .cast h m => .cast h (m.install p)

def sourceScopes (R : Root) (k : Nat) : ScopeOps (Code R k) k where
  rebase := fun {F} {s old} {a r} p hf ha n =>
    let b := Binding.nominal k s old n
    Code.cast (StockLazyQuantRun.familyRepaint (F:=F) (a:=a) (r:=r) b rfl rfl hf ha) (.paint [b] p)
  specialize := fun {F} {_s old} {a t r} p hf ha ht =>
    let b := Binding.actual old t ht
    Code.cast (StockLazyQuantRun.familyRepaint (F:=F) (a:=a) (r:=r) b rfl rfl hf ha) (.paint [b] p)

inductive Head (R : Root) (k : Nat) : Frame → Type where
  | rule {F : Frame} : Instr (Code R k) k F → Head R k F
  | ident {F : Frame} {a : E} {l r : Role} :
      Read F l (pos a) → Read F r (neg a) → Head R k F
  | demand {F D : Frame} {u : Handle R k F} : Leaf u → Mount k F D → Head R k D
  | guard {F D : Frame} : Guard R k F → Mount k F D → Head R k D
  | uncompiled {F D : Frame} : Handle R k F → Mount k F D → Head R k D

def Head.cast {R : Root} {k : Nat} {F D : Frame} (h : F = D) (q : Head R k F) : Head R k D :=
  match q with
  | .rule a => .rule (h ▸ a)
  | .ident l r => by cases h; exact .ident l r
  | .demand p m => .demand p (.cast h m)
  | .guard p m => .guard p (.cast h m)
  | .uncompiled p m => .uncompiled p (.cast h m)

def Head.paint {R : Root} {k : Nat} {F : Frame} (ρ : Ren k) (h : Head R k F) : Head R k (mapFrame ρ F) :=
  match h with
  | .rule a => .rule (a.paintHead ρ Code.paint)
  | .ident l r => .ident (StockScopeReady.readMap ρ l) (StockScopeReady.readMap ρ r)
  | .demand p m => .demand p (.paint ρ m)
  | .guard p m => .guard p (.paint ρ m)
  | .uncompiled p m => .uncompiled p (.paint ρ m)

def thinView {R : Root} {k : Nat} {F : Frame} (v : StockLazyShellLocal.View R k F) : Instr (Code R k) k F :=
  .thin v.pull (.authored v.h)

def shellHead {R : Root} {k : Nat} {F : Frame} (s : Shell R k F) : Instr (Code R k) k F :=
  match s with
  | .cut a l r w L K => .cut a l r w (.view L) (.view K)
  | .andF a b l r w L K => .andF a b l r w (.view L) (.view K)

def recipeHead {R : Root} {k : Nat} {F : Frame} (p : StockLazyQuantRun.Recipe R k F) :
    Instr (Code R k) k F :=
  match p with
  | .view v => thinView v
  | .notF a r h q => .notF a r h (.recipe q)
  | .andT a b l r h q => .andT a b l r h (.recipe q)
  | .notT a r h q => .notT a r h (.recipe q)

/-- This compiler examines the authored operation and ordered Reader,
not the value now stored at that slot. -/
def sleeve {k : Nat} {F : Frame} {site : Site} {n : Nat} {h : Hop}
    (p : PaidHop k site n F h) :
    Option (Sleeve k F (makeRows site F n (StockLazyLogicalPlan.Op.added h.op) ++ F)) := by
  cases h with
  | mk op i =>
    cases op with
    | notT a =>
      let q := StockLazyRouteEnv.principalRead p.focus (m:=pos (.neg a)) rfl
      exact some (.notT a _ q.2)
    | notF a =>
      let q := StockLazyRouteEnv.principalRead p.focus (m:=neg (.neg a)) rfl
      exact some (.notF a _ q.2)
    | andT a b =>
      let q := StockLazyRouteEnv.principalRead p.focus (m:=pos (.conj a b)) rfl
      exact some (.andT a b _ _ q.2)
    | allT s a w =>
      let q := StockLazyWitnessExec.fromHop p (s:=s) (a:=a) (w:=w) rfl
      exact some (.allT s a w _ q.operand q.typed)
    | fresh s a m =>
      let q := StockLazyRouteEnv.principalRead p.focus (m:=neg (.all s a)) rfl
      exact some (.fresh s a m _ q.2 (of_decide_eq_true p.constraint))
    | cutL _ | cutR _ | andF1 _ _ | andF2 _ _ => exact none

def unary {R : Root} {k : Nat} {F D : Frame} {site : Site} {n : Nat} {hs : List Hop}
    (w : Walk k site n F hs D) (tail : Code R k D) : Option (Code R k F) :=
  match w with
  | .done => some tail
  | .more p d => do
    let e ← sleeve p
    let q ← unary d tail
    pure (.sleeve e q)

theorem principalSlot {F : Frame} {h : Hop} (p : StockLazyLogicalPlan.Port F h)
    {m : Signed} (e : h.op.principal = some m) :
    h.principal = some (StockLazyRouteEnv.principalRead p e).2.slot := by
  cases p with
  | free _ none => simp [none] at e
  | found i sign r pos s q atSlot =>
    have same : sign = m := Option.some.inj (s.symm.trans e)
    cases same
    exact pos.trans (congrArg some atSlot.symm)

/-- Only a matched pair of opposed arms at the same actual ordered
principal slot makes a fork. Equal printing at a different slot fails. -/
def joinFork {R : Root} {k : Nat} {F : Frame} {site : Site} {n : Nat} {h j : Hop}
    (l : PaidHop k site n F h) (r : PaidHop k site n F j)
    (L : Code R k (makeRows site F n (StockLazyLogicalPlan.Op.added h.op) ++ F))
    (K : Code R k (makeRows site F n (StockLazyLogicalPlan.Op.added j.op) ++ F)) :
    Option (Code R k F) := by
  cases h with
  | mk op i =>
    cases j with
    | mk jp ix =>
      cases op <;> cases jp
      case andF1.andF2 a b c d =>
        if A : a = c then
          subst c
          if B : b = d then
            subst d
            if i = ix then
              let focus := StockLazyRouteEnv.principalRead l.focus (m:=neg (.conj a b)) rfl
              exact some (.fork a b _ _ focus.2 L K)
            else exact none
          else exact none
        else exact none
      all_goals exact none

/-- Shared prefix is compiled once. Only the recorded first split pairs
its two exact tails; neither tail's authored child is opened. -/
def merge {R : Root} {k : Nat} {F D P : Frame} {site : Site} {n : Nat} {ls rs : List Hop}
    (l : Walk k site n F ls D) (r : Walk k site n F rs P)
    (L : Code R k D) (K : Code R k P) : Option (Code R k F) :=
  match l,r with
  | .more (h:=h) p u,.more (h:=j) q v =>
    if e : j = h then do
      let s ← sleeve p
      let vt := e ▸ v
      let t ← merge u vt L K
      pure (.sleeve s t)
    else do
      let x ← unary u L
      let y ← unary v K
      joinFork p q x y
  | _,_ => none
termination_by structural l

def fromPlan {R : Root} {k : Nat} {F : Frame} {h : Handle R k F}
    (p : SealedHead R k F h) : Option (Code R k F) :=
  match p.arcs.length with
  | 1 => do
    let ⟨_,l⟩ ← p.suspended.choose 0
    match p.guard with
    | none => unary l.trace (.view l.view)
    | some _ => do
      let g ← p.guardAperture
      let owned : Guard R k g.D := ⟨F,h,p,g,rfl⟩
      merge g.actual l.trace (.guard owned) (.view l.view)
  | 2 => do
    let ⟨_,l⟩ ← p.suspended.choose 0
    let ⟨_,r⟩ ← p.suspended.choose 1
    merge l.trace r.trace (.view l.view) (.view r.view)
  | _ => none

def generatedHead {R : Root} {k : Nat} {F : Frame} : Code R k F → Option (Head R k F)
  | .view v => some (.rule (thinView v))
  | .sleeve s t => some (.rule (s.instruction t))
  | .fork a b l r h p q => some (.rule (.andF a b l r h p q))
  | .guard p => some (.guard p (.named _))
  | _ => none

def selectPlan {R : Root} {k : Nat} {F : Frame} (h : Handle R k F) : Option (Head R k F) := do
  let p ← StockLazyLogicalPlan.prepare h
  let c ← fromPlan p
  generatedHead c

def originalHead {R : Root} {k : Nat} {F : Frame} (hk : 1 < k) (p : Handle R k F) : Head R k F :=
  match tag : p.source.cursor.proof with
  | .wkL a q => .rule (thinView (StockIndexedCutTree.Full.Graft.LazyStructural.weakenL p a q tag))
  | .wkR a q => .rule (thinView (StockIndexedCutTree.Full.Graft.LazyStructural.weakenR p a q tag))
  | .unfocusL i q => .rule (thinView (StockLazyStructuralRun.unfocusView p .left i q tag))
  | .unfocusR i q => .rule (thinView (StockLazyStructuralRun.unfocusView p .right i q tag))
  | .ctrL q => .rule (thinView (StockIndexedCutTree.Full.Graft.LazyStructural.contractL p q tag))
  | .ctrR q => .rule (thinView (StockIndexedCutTree.Full.Graft.LazyStructural.contractR p q tag))
  | .cut a L K => .rule (shellHead (StockLazyShellLocal.reveal
      (.cut a L K tag (StockLazyShellLocal.cutInput (tag ▸ p.source.checked))) hk))
  | .andR L K => .rule (shellHead (StockLazyShellLocal.reveal
      (.andR L K tag (StockLazyShellLocal.andInput (tag ▸ p.source.checked))) hk))
  | _ =>
    match StockLazyTerminal.prepare p with
    | some (.bot _ h) => .rule (.bot h)
    | some (.ident _ _ l r _) => .ident l r
    | none =>
      match Leaf.prepare p with
      | some q => .demand q (.named F)
      | none =>
        match selectPlan p with
        | some s => s
        | none => .uncompiled p (.named F)

def revealHead {R : Root} {k : Nat} {F : Frame} (hk : 1 < k) : Code R k F → Head R k F
  | .authored h => originalHead hk h
  | .view v => .rule (thinView v)
  | .recipe r => .rule (recipeHead r)
  | .sleeve s t => .rule (s.instruction t)
  | .fork a b l r h p q => .rule (.andF a b l r h p q)
  | .guard g => .guard g (.named _)
  | .ready r => .rule (readyHead r Code.ready)
  | .paint ρ p => (revealHead hk p).paint ρ
  | .cast h p => (revealHead hk p).cast h

structure Pending (R : Root) (k : Nat) (C : Frame) where
  original : Frame
  live : Frame
  h : Handle R k original
  leaf : Leaf h
  mount : Mount k original live
  env : Env (Code R k) k C live

inductive Result (R : Root) (k : Nat) (C : Frame) where
  | act : Action (Code R k) k C → Result R k C
  | pending : Pending R k C → Result R k C
  | guard {F D : Frame} : Guard R k F → Mount k F D → Env (Code R k) k C D → Result R k C
  | uncompiled {F D : Frame} (p : Handle R k F) (m : Mount k F D) :
      Env (Code R k) k C D → Result R k C

def next {R : Root} {k : Nat} {C : Frame} (hk : 1 < k) : Cmd (Code R k) k C → Result R k C
  | .exec p g =>
    match revealHead hk p with
    | .rule i => .act (.go (exec i g))
    | .ident l r => .act (.go (.play (g.read l) (g.read r) (.nil _)))
    | .demand q m => .pending ⟨_,_,_,q,m,g⟩
    | .guard p m => .guard p m g
    | .uncompiled h m => .uncompiled h m g
  | .play p q z => .act (StockLazyUnifiedPlay.playStep (sourceScopes R k) p q z)
  | .arith d g j => .act (StockLazyUnifiedPlay.arithStep d g j)
  | .retLine d j => .act (StockLazyUnifiedPlay.retLineStep d j)

def seed {R : Root} {k : Nat} {F : Frame} (h : Handle R k F) : Cmd (Code R k) k F :=
  .exec (.authored h) (Env.seed F)


/-- A proof-side valuation, never an evaluator input. -/
structure Observation (R : Root) (k : Nat) where
  source : StockLazyRun.Realization R k
  guard : ∀ {F : Frame}, Guard R k F → StockReadyAll.SourceTree k F

def Code.picture {R : Root} {k : Nat} {F : Frame} (o : Observation R k) :
    Code R k F → StockReadyAll.SourceTree k F
  | .authored h => o.source h
  | .view v => v.plug (o.source v.h)
  | .recipe r => r.eager o.source
  | .sleeve s p => s.tree (p.picture o)
  | .fork a b l r h p q => .andF a b l r h (p.picture o) (q.picture o)
  | .guard g => o.guard g
  | .ready t => t
  | .paint ρ p => StockScopeReady.treeMap ρ (p.picture o)
  | .cast h p => StockScopeReady.transport h (p.picture o)

theorem exactScopePicture {R : Root} {k : Nat} (o : Observation R k) :
    StockLazyUnifiedPlay.ScopePicture (sourceScopes R k) (Code.picture o) := by
  constructor
  · intros; rfl
  · intros; rfl

theorem view_exec_exact {R : Root} {k : Nat} {C F : Frame} (hk : 1 < k)
    (v : StockLazyShellLocal.View R k F) (g : Env (Code R k) k C F) :
    next hk (.exec (.view v) g) = .act (.go (.exec (.authored v.h) (g.pull v.pull))) := rfl

theorem play_exact {R : Root} {k : Nat} {C : Frame} {A B : E} {n : Nat}
    (p : Cell (Code R k) k C (pos A)) (q : Cell (Code R k) k C (neg B))
    (z : StockReadyMath.Zig StockReadyMath.rootBeta A B n) (o : Observation R k) :
    (StockLazyUnifiedPlay.playStep (sourceScopes R k) p q z).picture (Code.picture o) =
      StockReadyAll.step (.play (p.picture (Code.picture o)) (q.picture (Code.picture o)) z) :=
  StockLazyUnifiedPlay.playPicture _ p q z _ (exactScopePicture o)

theorem mountedRequest {R : Root} {k : Nat} {F D : Frame} {h : Handle R k F}
    (q : Leaf h) (m : Mount k F D) (ρ : Ren k) :
    (Head.demand q m : Head R k D).paint ρ = .demand q (.paint ρ m) := rfl

#print axioms exactScopePicture
#print axioms play_exact


namespace Smoke

def firstGo (r : Root) : Bool :=
  match e : infer r.context r.original with
  | none => false
  | some q =>
    if k : 1 < r.context.length then
      match next k (seed (StockLazyShellLocal.rootHandle r q e k)) with
      | .act (.go _) => true
      | _ => false
    else false

theorem actual23 : StockLazyLogicalPlan.Smoke.fixtures.length = 23 ∧
    StockLazyLogicalPlan.Smoke.fixtures.all firstGo = true :=
  ⟨rfl,by decide⟩

end Smoke

#print axioms originalHead
#print axioms next
end StockLazyUnifiedFront
