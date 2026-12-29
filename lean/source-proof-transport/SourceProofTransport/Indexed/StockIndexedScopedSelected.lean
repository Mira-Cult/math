import SourceProofTransport.Indexed.StockIndexedLazyFreshCustody
import SourceProofTransport.Lazy.StockLazyQuantGuardMacro
import SourceProofTransport.Source.StockDeferredReadyAll
set_option autoImplicit false
namespace StockIndexedCutTree.Full.Graft.ScopedSelected
open RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockIndexedCutTree (Frame Read Role bracket)
open StockTheoryLeafEnvelope (Root construct)
open StockLazyShellLocal (Handle Leaf ScopedView)
open StockIndexedCutTree.AndGate (readParent)
open StockScopeReady (readMap treeMap)

def originalCode {R : Root} {k : Nat} {F : Frame} {h : Handle R k F} (s : Leaf h) :=
  match e : construct s.seal StockAllTheoryDirect.knownTheory with
  | none => none
  | some reply =>
    have valid := StockDeferredReadyAll.selected_audit e
    let annotated := Full.Lift.annotateTree k F [] reply.proof (by
      let roof := congrArg (fun C => reply.proof.check s.request.context.length C = true) s.exactRoof.symm
      let ht := congrArg (fun n => reply.proof.check n (bracket F) = true) s.exactHeight
      exact Eq.mp ht (Eq.mp roof (Bool.and_eq_true_iff.mp valid).2))
    some (⟨(reply, annotated.val),e,valid,annotated.property⟩ :
      { data : StockTheoryLeafEnvelope.Reply × ITree k F //
        construct s.seal StockAllTheoryDirect.knownTheory = some data.1 ∧
        data.1.proof.audit s.request.context.length s.request.target = true ∧
        data.2.erase = data.1.proof })

open StockLazyQuantGuardMacro (Roles Plan Boundary S0 S1 S2 S3 K ambient lift3 livePair liveOpposite liveGuard)
open StockLazyRun (Realization)
open StockReadyMath (liftRead)

def oldInBody {F : Frame} (r : Roles) (g b : E) {origin : Role} {s : Signed}
    (d : Read F origin s) : Read (S3 r g b F) origin s :=
  liftRead (liftRead (liftRead (liftRead (liftRead d
    ⟨r.sourceFocus,neg (E.neg (K g b))⟩) ⟨r.splitPair,pos (K g b)⟩)
    ⟨r.opposite,pos (E.neg b)⟩) ⟨r.guard,pos g⟩) ⟨r.payload,neg b⟩

theorem oldReadLifted {R : Root} {k : Nat} {C F : Frame} {f origin : Role}
    {g b : E} {r : Roles} {s : Signed} (p : Plan R k C F f g b r) (d : Read F origin s) :
    let z := StockLazyQuantGuardMacro.run p
    z.capture.read d =
      (((p.captured.read d).lift (livePair C f g b)).lift (liveOpposite C f g b)).lift
        (liveGuard C f g b) := by
  dsimp only [StockLazyQuantGuardMacro.run,ambient]
  rw [LazyCustody.readLift,LazyCustody.readLift,LazyCustody.readLift]

theorem oldReadAtBody {R : Root} {k : Nat} {C F : Frame} {f origin : Role}
    {g b : E} {r : Roles} {s : Signed} (p : Plan R k C F f g b r) (o : Realization R k)
    (d : Read F origin s) :
    let z := StockLazyQuantGuardMacro.run p
    (z.eagerEnv o).read (oldInBody r g b d) =
      ((((p.captured.read d).lift (livePair C f g b)).lift (liveOpposite C f g b)).lift
        (liveGuard C f g b)).eager o := by
  change ((StockLazyQuantGuardMacro.run p).capture.eager o).read d = _
  exact (StockLazyRun.Env.eager_read o (StockLazyQuantGuardMacro.run p).capture d).symm.trans
    (congrArg (fun w => w.eager o) (oldReadLifted p d))

theorem exactNewChild {R : Root} {k : Nat} {C F : Frame} {f : Role}
    {g b : E} {r : Roles} (p : Plan R k C F f g b r) (o : Realization R k) :
    let z := StockLazyQuantGuardMacro.run p
    (z.eagerEnv o).read (⟨0,rfl⟩ : Read (S3 r g b F) r.payload (neg b)) =
      .negOut (.neutral z.opposite) ∧
    (z.eagerEnv o).read (⟨1,rfl⟩ : Read (S3 r g b F) r.guard (pos g)) =
      .neutral z.guard ∧
    (z.eagerEnv o).read (⟨4,rfl⟩ : Read (S3 r g b F) r.sourceFocus (neg (E.neg (K g b)))) =
      .neutral (lift3 p.focus) := ⟨rfl,rfl,rfl⟩

def sourceLeaf {R : Root} {k : Nat} {C F : Frame} {f : Role} {g b : E} {r : Roles}
    (p : Plan R k C F f g b r) :=
  Leaf.prepare (StockLazyQuantGuardMacro.run p).body.original.h

theorem unchangedRequest {R : Root} {k : Nat} {C F : Frame} {f : Role} {g b : E} {r : Roles}
    (p : Plan R k C F f g b r) :
    sourceLeaf p = Leaf.prepare p.body.original.h := rfl

theorem exactBodyResume {R : Root} {k : Nat} {C F : Frame} {f : Role} {g b : E} {r : Roles}
    (p : Plan R k C F f g b r) (o : Realization R k)
    (s : Leaf (StockLazyQuantGuardMacro.run p).body.original.h)
    (selected : sourceLeaf p = some s) (answer : (originalCode s).isSome = true) :
    let z := StockLazyQuantGuardMacro.run p
    let body := LazyView.install z.body ((originalCode s).get answer).1.2
    (StockReadyAll.step (.exec (StockLazyQuantGuardMacro.partT body)
      (StockLazyQuantGuardMacro.withAnd (p.captured.eager o) p.focus)) =
        .go (.exec body (z.eagerEnv o))) ∧
    (StockReadyAll.step (.exec body (z.eagerEnv o)) =
      .go (.exec (treeMap z.body.overlay ((originalCode s).get answer).1.2)
        ((z.eagerEnv o).pull z.body.pull))) ∧
    sourceLeaf p = some s ∧ z.focus = lift3 p.focus := by
  exact ⟨StockLazyQuantGuardMacro.checkedBodyEntry p o _,
    LazyView.materializeOnce _ _ _,selected,rfl⟩

theorem resumedRead {R : Root} {k : Nat} {C F : Frame} {f owner : Role} {g b : E} {r : Roles}
    (p : Plan R k C F f g b r) (o : Realization R k)
    {sg : Signed} (d : Read p.body.original.canonical owner sg) :
    let z := StockLazyQuantGuardMacro.run p
    ((z.eagerEnv o).pull z.body.pull).read (readMap z.body.overlay d) =
      (z.eagerEnv o).read (Scope.readReframe z.body.frame
        (readMap z.body.overlay (readParent z.body.original.pull d))) :=
  LazyView.materialRead _ _ d

namespace Actual
open StockLazyQuantGuardMacro.Smoke (opened finalBoundary original)
open StockLazyQuantRun.Smoke (exactOldMaterialRequest q outer F high leafFrame markGuard guard0 markBody body0)

theorem actualFreshEnters (o : Realization _ 2) :
    (StockLazyQuantRun.fresh original.toFamily ((StockLazyRun.Env.seed F).lift high) (f:=q)
      ⟨1,rfl⟩).child.eager o =
      (StockLazyQuantGuardMacro.Phase.entered (p:=opened)).eager o :=
  original.entered_eager _ _ o

theorem onlyOriginalLeaf :
    sourceLeaf opened = exactOldMaterialRequest ∧
      (sourceLeaf opened).map (fun h => h.request.sourcePath) = some [0] ∧
      finalBoundary.body.original.h.source.cursor.targetPath = [0,0,0,0,0] :=
  ⟨rfl,rfl,rfl⟩

theorem originalCallerStillFive (o : Realization _ 2) :
    (finalBoundary.eagerEnv o).read (oldInBody _ _ _ (⟨0,rfl⟩ : Read F q (neg (.all 0 outer)))) =
      .neutral ⟨5,rfl⟩ := rfl

theorem actualPortsAfterPull :
    let v := finalBoundary.body
    (readParent v.pull (readMap v.overlay (⟨0,rfl⟩ : Read leafFrame markGuard (pos guard0)))).slot = 1 ∧
    (readParent v.pull (readMap v.overlay (⟨1,rfl⟩ : Read leafFrame markBody (neg body0)))).slot = 0 :=
  ⟨LazyView.originalSlot finalBoundary.body ⟨0,rfl⟩,
   LazyView.originalSlot finalBoundary.body ⟨1,rfl⟩⟩

def returnStatus : Option (List Nat × Bool) := do
  let s ← sourceLeaf opened
  let returned ← originalCode s
  return (s.request.sourcePath, returned.val.1.proof.audit 2 s.request.target)

#guard returnStatus == some ([0],true)

theorem selectedMaterialAudits : returnStatus = some ([0],true) := by decide +kernel
private theorem ownLeafSome : (sourceLeaf opened).isSome = true := rfl

def ownLeaf := (sourceLeaf opened).get ownLeafSome

theorem actualCanReturn :
    sourceLeaf opened = some ownLeaf ∧ (originalCode ownLeaf).isSome = true :=
  ⟨Option.eq_some_of_isSome ownLeafSome,by decide +kernel⟩

theorem selectedContinuation (o : Realization _ 2) :
    let installed := ((originalCode ownLeaf).get actualCanReturn.2).val.2
    StockReadyAll.step (.exec (LazyView.install finalBoundary.body installed) (finalBoundary.eagerEnv o)) =
      .go (.exec (treeMap finalBoundary.body.overlay installed)
        ((finalBoundary.eagerEnv o).pull finalBoundary.body.pull)) :=
  (exactBodyResume opened o ownLeaf actualCanReturn.1 actualCanReturn.2).2.1

#print axioms actualFreshEnters
#print axioms selectedMaterialAudits
#print axioms actualCanReturn
#print axioms selectedContinuation
#eval returnStatus

#print axioms onlyOriginalLeaf
#print axioms actualPortsAfterPull
#print axioms originalCallerStillFive
end Actual

#print axioms oldReadAtBody
#print axioms exactNewChild
#print axioms exactBodyResume
#print axioms resumedRead
end StockIndexedCutTree.Full.Graft.ScopedSelected

namespace StockIndexedCutTree.Full.Graft.GuardReceipt
open RichGentzen RichGentzen.Signed
open StockIndexedCutTree (Frame Row Role Read)
open StockReadyAll (Value Cmd Action step newRole)

theorem deferredNotT {k : Nat} {C : Frame} {a : E} {producer activatedOpposite : Role}
    (p : Read C producer (pos a)) (opp : Read C activatedOpposite (pos (E.neg a))) :
    step (.play (.neutral p) (.negOut (.neutral opp)) (.nil a) : Cmd k C) =
      .go (.play (.neutral opp) (.affirm (.castP (.nil a) (.neutral p))) (.nil (E.neg a))) := rfl

theorem visibleNotT {k : Nat} {C : Frame} {a : E} {producer activatedOpposite : Role}
    (p : Read C producer (pos a)) (opp : Read C activatedOpposite (pos (E.neg a))) :
    let x := newRole C activatedOpposite 0
    let added : Row := ⟨x,neg a⟩
    step (.play (.neutral opp) (.affirm (.castP (.nil a) (.neutral p))) (.nil (E.neg a)) : Cmd k C) =
      .notT a x opp (.play ((Value.castP (.nil a) (.neutral p)).lift added)
        (.neutral ⟨0,rfl⟩) (.nil a)) := rfl

def notTFocus {k : Nat} {C : Frame} : Action k C → Option (Role × Nat)
  | @Action.notT _ _ r _ _ h _ => some (r,h.slot)
  | _ => none

def demandNotT {k : Nat} {C : Frame} {a : E} {pR nR : Role}
    (p : Read C pR (pos a)) (n : Read C nR (pos (E.neg a))) : Action k C :=
  step (.play (.neutral n) (.affirm (.castP (.nil a) (.neutral p))) (.nil (E.neg a)))

theorem notT_exact {k : Nat} {C : Frame} {a : E} {pR nR : Role}
    (p : Read C pR (pos a)) (n : Read C nR (pos (E.neg a))) :
    notTFocus (demandNotT (k:=k) p n) = some (nR,n.slot) := rfl

theorem wrongOppositeRefused {k : Nat} {C : Frame} {a : E} {pR nR wrongR : Role}
    (p : Read C pR (pos a)) (n : Read C nR (pos (E.neg a)))
    (wrong : Read C wrongR (pos (E.neg a))) (different : (nR,n.slot) ≠ (wrongR,wrong.slot)) :
    notTFocus (demandNotT (k:=k) p wrong) ≠ notTFocus (demandNotT (k:=k) p n) := by
  rw [notT_exact,notT_exact]
  intro h
  exact different (Option.some.inj h).symm

#print axioms wrongOppositeRefused
#print axioms deferredNotT
#print axioms visibleNotT
end StockIndexedCutTree.Full.Graft.GuardReceipt
