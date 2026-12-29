import SourceProofTransport.Indexed.StockIndexedUnifiedPRTableAt
import SourceProofTransport.Indexed.StockIndexedUnifiedDeterministic
import SourceProofTransport.Indexed.StockIndexedUnifiedFiniteWords

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRMount
open Aperture.Bridge Aperture.Code Aperture.Batch
open RichGentzen StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell (Env)
open StockLazyUnifiedCommand (Cmd)
open StockLazyUnifiedFront (Code Mount Pending next Result Guard)
open StockLazyUnifiedGuardPublish (GuardBody)
open StockIndexedUnifiedBadPrefix (Cursor)
open StockIndexedUnifiedDeterministic (tryStep)
open StockIndexedUnifiedGuardSelector (chooseGuardBody)
open StockArithmeticTerminal (badRoof)
open StockIndexedUnifiedPRScaffold (nodeCode vec)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRPaintThin (node2 node2Exact node3 node3Exact)
open StockIndexedUnifiedPRTable
open StockIndexedUnifiedPRTableAt
open StockIndexedUnifiedFiniteWords

def mountWord {k : Nat} {F D : Frame} : Mount k F D → Nat
  | .named F => nodeCode 130 [frameWord F]
  | .paint rho m => nodeCode 131 [renWord rho,mountWord m]
  | .cast _ m => nodeCode 132 [mountWord m]

def mountStep : PR 3 :=
  let m := PR.proj 0
  let t := PR.proj 1
  let y := PR.proj 2
  matchTag m 130 y
    (matchTag m 131 (node2 40 (field m 1) (priorPR m (field m 2) t))
      (matchTag m 132 (unary 41 (priorPR m (field m 1) t)) .zero))

def mountModel (m t port : Nat) : Nat :=
  let f := inspectWord m
  if f 0 = 130 then port
  else if f 0 = 131 then nodeCode 40 [f 1,inspectWord t (m-(f 2+1))]
  else if f 0 = 132 then nodeCode 41 [inspectWord t (m-(f 1+1))]
  else 0

theorem mountRun (m t v : Nat) : run3 mountStep m t v = mountModel m t v := by
  unfold run3 mountStep mountModel
  simp only [matchTagRun,fieldRun,priorEval,unaryExact,node2Exact,PR.eval]
  rfl

def MountRel {R : Root} {k : Nat} {F : Frame} (W : ArenaWords R k) (body : Code R k F)
    (w u : Nat) : Prop :=
  ∀ {D : Frame} (m : Mount k F D), mountWord m = w → u = codeWord W (m.install body)

set_option linter.unusedSimpArgs false in
theorem mountLocal {R : Root} {k : Nat} {F : Frame} (W : ArenaWords R k)
    (body : Code R k F) (w t : Nat) (sub : OnTable (MountRel W body) w t) :
    MountRel W body w (run3 mountStep w t (codeWord W body)) := by
  intro D m e
  subst w
  rw [mountRun]
  have child {E : Frame} (p : Mount k F E) (lt : mountWord p < mountWord m) :=
    sub _ lt p rfl
  cases m
  case named => simp [mountModel,mountWord,inspectNode,Mount.install]
  case paint r m =>
    have h := child m (inNodeStrict 131 _ _ (by simp))
    simp only [mountWord] at h
    simp [mountModel,mountWord,inspectNode,h,Mount.install,codeWord]
  case cast m h =>
    have c := child m (inNodeStrict 132 _ _ (by simp))
    simp only [mountWord] at c
    simp [mountModel,mountWord,inspectNode,c,Mount.install,codeWord]

def mountPR : PR 2 := appendAt mountStep

theorem mountExact {R : Root} {k : Nat} {F D : Frame} (W : ArenaWords R k)
    (body : Code R k F) (m : Mount k F D) :
    test mountPR (mountWord m) (codeWord W body) = codeWord W (m.install body) :=
  courseAtExact mountStep (codeWord W body) (MountRel W body) (mountLocal W body) (mountWord m) m rfl

/-- Accepts only a literal payload already prepared by the authentic
old request. No PR provider search or arbitrary proof authorization is
claimed by this pure mounting operation. -/
def publishPR : PR 5 := node3 85 (.proj 0)
  (two mountPR (.proj 1) (node2 39 (.proj 2) (.proj 3))) (.proj 4)

theorem publishExact {R : Root} {k : Nat} {C F D : Frame} (W : ArenaWords R k)
    (m : Mount k F D) (e : Env (Code R k) k C D) (body : Full.ITree k F) :
    StockIndexedUnifiedPRScope.run5 publishPR
      (frameWord C) (mountWord m) (frameWord F) (treeWord body) (captureWord D (envWords W e)) =
    commandWord W (.exec (m.install (.ready body)) e) := by
  unfold StockIndexedUnifiedPRScope.run5 publishPR
  rw [node3Exact,runTwo,node2Exact]
  change nodeCode 85 [frameWord C,test mountPR (mountWord m) (codeWord W (.ready body)),
    captureWord D (envWords W e)] = _
  rw [mountExact]
  rfl

theorem actualGuardPublish {R : Root} {k : Nat} (hk : 1 < k) {C F D : Frame}
    (W : ArenaWords R k) (s : Cmd (Code R k) k C) (old : badRoof (bracket C) = true)
    (g : Guard R k F) (m : Mount k F D) (e : Env (Code R k) k C D)
    (b : GuardBody g) (actual : next hk s = .guard g m e)
    (served : chooseGuardBody g = some b) :
    (tryStep hk (⟨C,s,old⟩ : Cursor R k)).map (fun t => commandWord W t.val.cmd) =
      some (StockIndexedUnifiedPRScope.run5 publishPR
        (frameWord C) (mountWord m) (frameWord F) (treeWord b.body) (captureWord D (envWords W e))) := by
  rw [publishExact]
  unfold tryStep
  split
  · rename_i hit
    rw [actual] at hit
    contradiction
  · rename_i hit
    rw [actual] at hit
    contradiction
  · rename_i F' D' g' m' e' hit
    rw [actual] at hit
    cases hit
    rw [served]
    rfl
  · rename_i hit
    rw [actual] at hit
    contradiction

theorem actualTheoryPublish {R : Root} {k : Nat} (hk : 1 < k) {C : Frame}
    (W : ArenaWords R k) (s : Cmd (Code R k) k C) (old : badRoof (bracket C) = true)
    (p : Pending R k C) (actual : next hk s = .pending p)
    (q : StockPreparedReady.Installed p.leaf.seal StockAllTheoryReadyUnified.policy p.original)
    (served : StockPreparedReady.prepareStart p.leaf.seal StockAllTheoryReadyUnified.policy p.original p.leaf.exactRoof = some q) :
    let literal := Eq.mp (congrArg (fun n => StockReadyAll.SourceTree n p.original) p.leaf.exactHeight) q.machine.typed
    (tryStep hk (⟨C,s,old⟩ : Cursor R k)).map (fun t => commandWord W t.val.cmd) =
      some (StockIndexedUnifiedPRScope.run5 publishPR
        (frameWord C) (mountWord p.mount) (frameWord p.original) (treeWord literal)
        (captureWord p.live (envWords W p.env))) := by
  have yes := p.attempt_exact StockAllTheoryReadyUnified.policy q served
  dsimp only
  rw [publishExact]
  unfold tryStep
  split
  · rename_i hit
    rw [actual] at hit
    contradiction
  · rename_i p' hit
    rw [actual] at hit
    cases hit
    split
    · rename_i refused
      rw [yes] at refused
      contradiction
    · rename_i computed receipt
      rw [yes] at receipt
      cases receipt
      rfl
  · rename_i hit
    rw [actual] at hit
    contradiction
  · rename_i hit
    rw [actual] at hit
    contradiction

#print axioms mountExact
#print axioms publishExact
#print axioms actualGuardPublish
#print axioms actualTheoryPublish
end StockIndexedUnifiedPRMount
