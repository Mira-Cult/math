import SourceProofTransport.Indexed.StockIndexedUnifiedFrontend23

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedBoundaries
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell (Env)
open StockLazyUnifiedFront (Code Head Guard Mount Pending Result next)
open StockLazyUnifiedCommand (Cmd)
open StockLazyUnifiedPlay (Action)
open StockIndexedNegativeObservation (Key)
open TypedPartialObservation

inductive MatKey (R : Root) (k : Nat) where
  | leaf : Key R k → MatKey R k
  | guard : Frame → StockLogicalInput23.GuardRequest → MatKey R k

def MatReply {R : Root} {k : Nat} : MatKey R k → Type
  | .leaf q => StockIndexedNegativeObservation.Reply q
  | .guard F _ => StockIndexedCutTree.Full.ITree k F

def guardKey {R : Root} {k : Nat} {F : Frame} (g : Guard R k F) : MatKey R k :=
  .guard F g.aperture.source

/-- Prefix-effective local output. Both publication arms contain
the actual suspended capture and scope. None of their constructors
reaches through the sibling or invents material for a held head. -/
inductive Shown (R : Root) (k : Nat) (C : Frame) where
  | onward : Action (Code R k) k C → Shown R k C
  | unopened {F D : Frame} : StockLazyShellLocal.Handle R k F → Mount k F D →
      Env (Code R k) k C D → Shown R k C
  | leafBody (p : Pending R k C) :
      MatReply (.leaf (StockIndexedUnifiedFrontend23.Pending.key p)) → Shown R k C
  | guardBody {F D : Frame} (g : Guard R k F) : Mount k F D → Env (Code R k) k C D →
      MatReply (guardKey g) → Shown R k C

def viewResult {R : Root} {k : Nat} {C : Frame} :
    Result R k C → Script (MatReply (R:=R) (k:=k)) (Shown R k C)
  | .act a => .ret (.onward a)
  | .uncompiled p m g => .ret (.unopened p m g)
  | .pending p => .ask (.leaf (StockIndexedUnifiedFrontend23.Pending.key p)) (fun b => .ret (.leafBody p b))
  | .guard g m e => .ask (guardKey g) (fun b => .ret (.guardBody g m e b))

def observeBoundary {R : Root} {k : Nat} {C : Frame} (hk : 1 < k) (c : Cmd (Code R k) k C) :=
  viewResult (next hk c)

def resumeShown {R : Root} {k : Nat} {C : Frame} :
    Shown R k C → Option (Cmd (Code R k) k C)
  | .leafBody p b => some (StockIndexedUnifiedFrontend23.resume p b)
  | .guardBody _ m g b => some (.exec (m.install (.ready b)) g)
  | _ => none

theorem onlyExactLeaf {R : Root} {k : Nat} {C : Frame} (hk : 1 < k) (c : Cmd (Code R k) k C)
    (p : Pending R k C) (reached : next hk c = .pending p)
    (v : Valuation (MatReply (R:=R) (k:=k)))
    (noneHere : v (.leaf (StockIndexedUnifiedFrontend23.Pending.key p)) = none) :
    run v (observeBoundary hk c) =
      ⟨[],.pending (.leaf (StockIndexedUnifiedFrontend23.Pending.key p)) (fun b => .ret (.leafBody p b))⟩ := by
  simp [observeBoundary,reached,viewResult,run,noneHere]

theorem onlyExactGuard {R : Root} {k : Nat} {C F D : Frame} (hk : 1 < k) (c : Cmd (Code R k) k C)
    (g : Guard R k F) (m : Mount k F D) (e : Env (Code R k) k C D) (reached : next hk c = .guard g m e)
    (v : Valuation (MatReply (R:=R) (k:=k))) (noneHere : v (guardKey g) = none) :
    run v (observeBoundary hk c) = ⟨[],.pending (guardKey g) (fun b => .ret (.guardBody g m e b))⟩ := by
  simp [observeBoundary,reached,viewResult,run,noneHere]

theorem publishedExactGuard {R : Root} {k : Nat} {C F D : Frame} (hk : 1 < k) (c : Cmd (Code R k) k C)
    (g : Guard R k F) (m : Mount k F D) (e : Env (Code R k) k C D) (reached : next hk c = .guard g m e)
    (v : Valuation (MatReply (R:=R) (k:=k))) (b : MatReply (guardKey g))
    (pub : v (guardKey g) = some b) :
    run v (observeBoundary hk c) = ⟨[⟨guardKey g,b⟩],.complete (.guardBody g m e b)⟩ ∧
    resumeShown (.guardBody g m e b) = some (.exec (m.install (.ready b)) e) := by
  exact ⟨by simp [observeBoundary,reached,viewResult,run,pub,TypedPartialObservation.push],rfl⟩

theorem exactBoundaryLocality {R : Root} {k : Nat} {C : Frame} (hk : 1 < k) (c : Cmd (Code R k) k C)
    (old new : Valuation (MatReply (R:=R) (k:=k)))
    (same : agrees new (run old (observeBoundary hk c)).support)
    (missing : match (run old (observeBoundary hk c)).out with
      | .pending q _ => new q = none
      | .complete _ => True) :
    run new (observeBoundary hk c) = run old (observeBoundary hk c) :=
  by
    cases h : (run old (observeBoundary hk c)).out with
    | complete a => exact completedStable old new _ same h
    | pending q k =>
      exact pendingStable old new _ same h (by simpa only [h] using missing)

theorem heldIsNotWait {R : Root} {k : Nat} {C F D : Frame} (hk : 1 < k) (c : Cmd (Code R k) k C)
    (h : StockLazyShellLocal.Handle R k F) (m : Mount k F D) (e : Env (Code R k) k C D)
    (observed : next hk c = .uncompiled h m e) (v : Valuation (MatReply (R:=R) (k:=k))) :
    run v (observeBoundary hk c) = ⟨[],.complete (.unopened h m e)⟩ := by
  simp [observeBoundary,observed,viewResult,run]

def Guard.toOriginalTree {R : Root} {k : Nat} {F : Frame} (g : Guard R k F)
    (kit : StockLogicalInput23.NatKit) : Option (StockIndexedCutTree.Full.ITree k F) := do
  let (_,p) ← g.sealed.serveGuard g.aperture.source kit
  if receipt : p.check k (bracket F) = true then
    pure (StockIndexedCutTree.Full.Lift.annotateTree k F g.owner.source.path p receipt).val
  else none

def guardOnly {R : Root} {k : Nat} {F : Frame} (g : Guard R k F) (v : MatReply (guardKey g)) :
    Valuation (MatReply (R:=R) (k:=k))
  | .leaf _ => none
  | .guard frame key =>
    if fr : F = frame then
      if key = g.aperture.source then
        some (Eq.mp (congrArg (StockIndexedCutTree.Full.ITree k) fr) v)
      else none
    else none

theorem guardOnlyOwn {R : Root} {k : Nat} {F : Frame} (g : Guard R k F) (v : MatReply (guardKey g)) :
    guardOnly g v (guardKey g) = some v := by
  simp [guardOnly,guardKey]
  rfl

theorem guardOnlyNeverLeaf {R : Root} {k : Nat} {F : Frame} (g : Guard R k F) (v : MatReply (guardKey g))
    (q : Key R k) : guardOnly g v (.leaf q) = none := rfl

namespace Smoke
open StockLazyLogicalPlan.Smoke (existRoot exH0)

def selected (right : Bool) {R : Root} {k : Nat} {C : Frame} :
    Action (Code R k) k C → Option ((D : Frame) × Cmd (Code R k) k D)
  | .go c => some ⟨C,c⟩
  | .andT _ _ _ _ _ c => some ⟨_,c⟩
  | .andF _ _ _ _ _ c d => if right then some ⟨_,d⟩ else some ⟨_,c⟩
  | .notT _ _ _ c => some ⟨_,c⟩
  | .notF _ _ _ c => some ⟨_,c⟩
  | .fresh _ _ _ _ _ _ c => some ⟨_,c⟩
  | .betaT _ _ _ _ _ c => some ⟨_,c⟩
  | .betaF _ _ _ _ _ c => some ⟨_,c⟩
  | .allT _ _ _ _ _ _ c => some ⟨_,c⟩
  | _ => none

def findGuard {R : Root} {k : Nat} (hk : 1 < k) (right : Bool) :
    Nat → ((C : Frame) × Cmd (Code R k) k C) → Option (Site × Site × Nat × Bool × Bool × Nat × Nat)
  | 0,_ => none
  | n+1,⟨_,c⟩ =>
    match next hk c with
    | .act a => (selected right a).bind (findGuard hk right n)
    | .guard g m e =>
      let seen := run (fun _ => none) (viewResult (.guard g m e))
      let pending := match seen.out with | .pending _ _ => true | _ => false
      do
        let proof ← Guard.toOriginalTree g StockLogicalInput23.noKit
        let paid := run (guardOnly g proof) (viewResult (.guard g m e))
        let complete := match paid.out with | .complete (.guardBody ..) => true | _ => false
        some (g.owner.source.path,g.aperture.source.relativeGuardPath, g.aperture.source.prefixLen,
          pending,complete,seen.support.length,paid.support.length)
    | .pending _ | .uncompiled .. => none

def originalGuard : Option (Site × Site × Nat × Bool × Bool × Nat × Nat) :=
  findGuard (by decide) false 32 ⟨_,StockLazyUnifiedFront.seed exH0⟩

#guard originalGuard == some ([],[0,0,0,0],4,true,true,0,1)
end Smoke

#print axioms onlyExactLeaf
#print axioms onlyExactGuard
#print axioms publishedExactGuard
#print axioms exactBoundaryLocality
#print axioms heldIsNotWait
end StockIndexedUnifiedBoundaries
