import SourceProofTransport.Lazy.StockLazyCutSentinel
import SourceProofTransport.Indexed.StockIndexedLazyStructural
import SourceProofTransport.Indexed.StockIndexedLazyCustody
set_option autoImplicit false

/-! Only the actually selected source leaf can inspect a material
provider. A dormant child may change its provider or even its suspended
command; this does not make its occurrence or receipt interchangeable. -/
namespace StockIndexedCutTree.Full.Graft.LazyNoninterference

open RichGentzen RichGentzen.Signed
open StockIndexedCutTree (Role Row Frame Read ThinMap bracket)
open StockIndexedCutTree.AndGate (readParent parentIndex)
open StockLazyRun (Cmd Action Demand Env Reached trackWith QuietWork)
open StockTheoryLeafEnvelope (Root Kit Reply construct)
open StockLazyShellLocal (View Handle)
open LazyCustody (Live readPull)

abbrev Stepper (R : Root) (k : Nat) := ∀ {C : Frame}, Cmd R k C → Action R k C

/-- Compare exactly the observations on the followed branch. The arm
that is not entered may contain a different command; no hypothesis is
made about a transition of that command. -/
inductive Agreement {R : Root} {k : Nat} (f g : Stepper R k) :
    Bool → Nat → Live R k → Prop where
  | stopped (right : Bool) (j : Live R k) : Agreement f g right 0 j
  | request {C : Frame} {j : Cmd R k C} (right : Bool) (fuel : Nat) (d : Demand R k C) :
      f j = .request d → g j = .request d → Agreement f g right (fuel+1) ⟨C,j⟩
  | reveal {C : Frame} {j q : Cmd R k C} {right : Bool} {fuel : Nat} :
      f j = .reveal q → g j = .reveal q → Agreement f g right fuel ⟨C,q⟩ →
      Agreement f g right (fuel+1) ⟨C,j⟩
  | go {C : Frame} {j q : Cmd R k C} {right : Bool} {fuel : Nat} :
      f j = .go q → g j = .go q → Agreement f g right fuel ⟨C,q⟩ →
      Agreement f g right (fuel+1) ⟨C,j⟩
  | left {C : Frame} {j : Cmd R k C} {a b : E} {l r owner : Role} {fuel : Nat}
      {h : Read C owner (neg (.conj a b))} {L : Cmd R k (⟨l,neg a⟩::C)}
      {Q₁ Q₂ : Cmd R k (⟨r,neg b⟩::C)} :
      f j = .andF a b l r h L Q₁ → g j = .andF a b l r h L Q₂ →
      Agreement f g false fuel ⟨_,L⟩ → Agreement f g false (fuel+1) ⟨C,j⟩
  | right {C : Frame} {j : Cmd R k C} {a b : E} {l r owner : Role} {fuel : Nat}
      {h : Read C owner (neg (.conj a b))} {L₁ L₂ : Cmd R k (⟨l,neg a⟩::C)}
      {Q : Cmd R k (⟨r,neg b⟩::C)} :
      f j = .andF a b l r h L₁ Q → g j = .andF a b l r h L₂ Q →
      Agreement f g true fuel ⟨_,Q⟩ → Agreement f g true (fuel+1) ⟨C,j⟩

theorem Agreement.sameDemand {R : Root} {k : Nat} {f g : Stepper R k}
    {right : Bool} {fuel : Nat} {j : Live R k} (e : Agreement f g right fuel j) :
    trackWith f right fuel j = trackWith g right fuel j := by
  induction e with
  | stopped => rfl
  | request _ _ _ left right =>
    simp only [trackWith,left,right]
  | reveal left right tail ih => simp only [trackWith,left,right,ih]
  | go left right tail ih => simp only [trackWith,left,right,ih]
  | left l r tail ih => simp [trackWith,l,r,ih]
  | right l r tail ih => simp [trackWith,l,r,ih]

def serveWith {R : Root} {k : Nat} (K : Kit) (s : Reached R k) : Option Reply :=
  construct s.held.leaf.seal K

def runWith {R : Root} {k : Nat} (f : Stepper R k) (provider : Kit) (right : Bool)
    (fuel : Nat) (j : Live R k) : Option Reply :=
  (trackWith f right fuel j).bind (serveWith provider)

theorem onePort {R : Root} {k : Nat} (K K' : Kit) (s : Reached R k)
    (agree : K s.held.leaf.request = K' s.held.leaf.request) :
    serveWith K s = serveWith K' s := by
  unfold serveWith construct
  change (K s.held.leaf.request).bind _ = (K' s.held.leaf.request).bind _
  rw [agree]

/-- Off-prefix provider differences are irrelevant, and a difference
at an unselected occurrence has no effect even when its formula or raw
material equals the one selected. -/
theorem offPrefix {R : Root} {k : Nat} {f g : Stepper R k}
    {right : Bool} {fuel : Nat} {j : Live R k}
    (same : Agreement f g right fuel j) (K K' : Kit)
    (only : ∀ reached, trackWith f right fuel j = some reached →
      K reached.held.leaf.request = K' reached.held.leaf.request) :
    runWith f K right fuel j = runWith g K' right fuel j := by
  unfold runWith
  rw [← same.sameDemand]
  cases h : trackWith f right fuel j with
  | none => rfl
  | some s => exact onePort K K' s (only s h)

/-- Real pull of a deferred weak/contract route adds one proper tick.
It is not a possible or speculative request; both sides below continue
from the same child command and the same captured environment. -/
theorem pull_prefix {R : Root} {k : Nat} {C F : Frame}
    (h : 1 < k) (v : View R k F) (g : Env R k C F)
    (right : Bool) (fuel : Nat) :
    trackWith (StockLazyRun.next h) right (fuel+1) ⟨C,.pull v g⟩ =
      (trackWith (StockLazyRun.next h) right fuel ⟨C,.source v.h (g.pull v.pull)⟩).map
        (fun t => {t with work := .localStep :: t.work}) := by
  simp only [trackWith,StockLazyRun.next]
  cases e : trackWith (StockLazyRun.next h) right fuel ⟨C,.source v.h (g.pull v.pull)⟩ <;> rfl

theorem pull_prepared {R : Root} {k : Nat} {C F : Frame}
    (h : 1 < k) (v : View R k F) (g : Env R k C F)
    (right : Bool) (fuel : Nat) (K : Kit) :
    runWith (StockLazyRun.next h) K right (fuel+1) ⟨C,.pull v g⟩ =
      runWith (StockLazyRun.next h) K right fuel ⟨C,.source v.h (g.pull v.pull)⟩ := by
  unfold runWith
  rw [pull_prefix]
  cases e : trackWith (StockLazyRun.next h) right fuel ⟨C,.source v.h (g.pull v.pull)⟩ <;> rfl

theorem aliasLaw {R : Root} {k : Nat} {C F : Frame} {u : Handle R k F}
    {mode : LazyStructural.Shift} {P : Br} {v : View R k F}
    (law : LazyStructural.ShiftLaw u mode P v) (env : Env R k C F)
    {r : Role} {m : Signed} (read : Read v.canonical r m) :
    ∃ original : Read F r m, original.slot = LazyStructural.shiftSlot mode P.length read.slot ∧
      (env.pull v.pull).read read = env.read original := by
  refine ⟨readParent v.pull read,?_,readPull env v.pull read⟩
  have h := StockIndexedCutTree.AndGate.readParent_index v.pull read
  rw [law.positions,ite_eq_left (Deferred.readInBounds read)] at h
  exact (Option.some.inj h).symm

theorem sameRoleThroughOneMorePull {R : Root} {k : Nat} {C F D H : Frame}
    (g : Env R k C F) (first : ThinMap F D) (second : ThinMap D H)
    {r : Role} {s : Signed} (q : Read H r s) :
    ((g.pull first).pull second).read q =
      (g.pull (StockLazyShellLocal.Thin.thenDo first second)).read q := by
  rw [readPull,readPull,readPull,LazyView.thenDo_exact]


open StockLazyWeakId (Side weakInput weakView)

def weakPrefix {R : Root} {k : Nat} {F : Frame} (h : Handle R k F)
    (s : Side) (a : Z3Source.Fm) (p : Z3Source.Pf) (tag : h.source.cursor.proof = s.apply a p) : Br :=
  (s.split h.source.cursor a (weakInput (tag ▸ h.source.checked)).child).1

/-- This proof is for the actual source-Id/weak dispatcher adapter used
by the sentinel runs, not merely a new implementation of its route. -/
theorem weakViewLaw {R : Root} {k : Nat} {F : Frame} (h : Handle R k F)
    (s : Side) (a : Z3Source.Fm) (p : Z3Source.Pf) (tag : h.source.cursor.proof = s.apply a p) :
    LazyStructural.ShiftLaw h .weaken (weakPrefix h s a p tag) (weakView h s a p tag) := by
  let I := weakInput (tag ▸ h.source.checked)
  let z := s.split h.source.cursor a I.child
  have frame : bracket F = z.1 ++ z.2.1 :: z.2.2 :=
    h.frame.trans ((congrArg (StockNominalShells.bracket
      (StockTheoryLeafEnvelope.nominal h.source.cursor.binders) h.source.cursor.ctx) I.conclusion).trans
      (s.shift h.source.cursor a I.child))
  unfold weakView
  dsimp only
  generalize hs : StockLazyShellLocal.splitFrame z.1 (z.2.1::z.2.2) frame = t
  cases t with
  | mk P M j pEq mEq =>
    cases M with
    | nil => simp [bracket] at mEq
    | cons x D =>
      have n : P.length = z.1.length := by
        have eq := congrArg List.length pEq
        simpa [bracket] using eq
      refine ⟨rfl,?_,rfl,?_⟩
      · change h.source.cursor.targetPath ++ [] ++ [0] = _
        simp
      · intro i
        change parentIndex ((congrArg (fun Q => ThinMap Q (P++D)) j).mpr (StockLazyShellLocal.Thin.drop x P D)) i =
          if i < (P++D).length then some (LazyView.dropSlot z.1.length i) else none
        rw [LazyView.castThin_mpr_index j.symm rfl,LazyView.drop_index,n]

theorem weakLeftGenuine {R : Root} {k : Nat} {C F : Frame} (hk : 1 < k) (h : Handle R k F)
    (g : Env R k C F) (a : Z3Source.Fm) (p : Z3Source.Pf)
    (tag : h.source.cursor.proof = .wkL a p) :
    StockLazyWeakId.next hk (.source h g) = .reveal (.pull (weakView h .left a p tag) g) := by
  simp only [StockLazyWeakId.next]
  split <;> simp_all
  case h_1 x q eq =>
    obtain ⟨e₁,e₂⟩ := Z3Source.Pf.wkL.inj (tag.symm.trans eq)
    subst x
    subst q
    rfl
  case h_2 x q eq => cases tag.symm.trans eq
  case h_3 x eq => cases tag.symm.trans eq

theorem weakRightGenuine {R : Root} {k : Nat} {C F : Frame} (hk : 1 < k) (h : Handle R k F)
    (g : Env R k C F) (a : Z3Source.Fm) (p : Z3Source.Pf)
    (tag : h.source.cursor.proof = .wkR a p) :
    StockLazyWeakId.next hk (.source h g) = .reveal (.pull (weakView h .right a p tag) g) := by
  simp only [StockLazyWeakId.next]
  split <;> simp_all
  case h_1 x q eq => cases tag.symm.trans eq
  case h_2 x q eq =>
    obtain ⟨e₁,e₂⟩ := Z3Source.Pf.wkR.inj (tag.symm.trans eq)
    subst x
    subst q
    rfl
  case h_3 x eq => cases tag.symm.trans eq

#print axioms weakViewLaw
#print axioms weakLeftGenuine
#print axioms weakRightGenuine
namespace Actual
open StockLazyWeakId.Smoke (ignoreRoot forceRoot ignoreBlocked forceRestored forceBlocked
  sameRootGoal Trial ignore_exact force_exact restore_exact)

def material {R : Root} (t : Option (Trial R 2)) :=
  (t.bind Trial.commit).map (fun c => c.install.result.reply.proof)


structure Nat0Site (p : StockTheoryLeafEnvelope.Request) : Prop where
  rule : p.rule = .eqRefl .nat (.num .zero)
  context : p.context = StockLazyShellLocal.Smoke.C
  scope : p.scope = []
  goal : p.target = [neg StockLazyShellLocal.Smoke.ea]
  slot : StockTheoryRelationAdapters.physical p (.right 0)
    (neg StockLazyShellLocal.Smoke.ea) = some 0

def projected (r : StockTheoryLeafEnvelope.Request) := (r.rule,r.context,r.scope,r.target,
  StockTheoryRelationAdapters.physical r (.right 0) (neg StockLazyShellLocal.Smoke.ea))

def commonProjected := projected StockLazyShellLocal.Smoke.leftBooked.request

theorem projectedDefinesSite (req : StockTheoryLeafEnvelope.Request)
    (eq : projected req = commonProjected) : Nat0Site req := by
  change projected req =
    (.eqRefl .nat (.num .zero),StockLazyShellLocal.Smoke.C,[],[neg StockLazyShellLocal.Smoke.ea],some 0) at eq
  simp only [projected,Prod.mk.injEq] at eq
  exact ⟨eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2⟩

def projectedBooked {R : Root} (x : Option (Trial R 2)) :=
  x.bind fun t => match t with
    | .refused _ => none
    | .funded u => some (projected u.port.held.leaf.request)

theorem bothInputs :
    projectedBooked ignoreBlocked = some commonProjected ∧
    projectedBooked forceRestored = some commonProjected := ⟨rfl,rfl⟩

theorem projectedActual {R : Root} {x : Option (Trial R 2)}
    {done : StockLazyRun.Completed R 2}
    (found : x.bind Trial.commit = some done) (profile : projectedBooked x = some commonProjected) :
    Nat0Site done.atPort.held.leaf.request := by
  cases x with
  | none => contradiction
  | some t =>
    cases t with
    | refused => contradiction
    | funded p =>
      have eq : p.finish = done := Option.some.inj found
      subst done
      exact projectedDefinesSite _ (Option.some.inj profile)

def canonicalPair : StockNatMatrixCov.NatPair :=
  let ν := StockTheoryLeafEnvelope.nominal []
  let N : StockNatMatrixCov.NumPlan :=
    ⟨.zero,[],StockTheoryNatCovKits.selfLayout ν StockLazyShellLocal.Smoke.C 0⟩
  ⟨[neg StockLazyShellLocal.Smoke.ea],N,N,.refl .zero⟩

def canonicalMaterial := (StockNatMatrixCov.NatPair.solve 2 canonicalPair).map StockLogicalBase.embed

theorem providerMaterial {p : StockTheoryLeafEnvelope.Request} (h : Nat0Site p) :
    (StockAllTheoryDirect.knownTheory p).map StockTheoryLeafEnvelope.Reply.proof = canonicalMaterial := by
  have branch : StockAllTheoryDirect.knownTheory p = StockTheoryNatCovKits.knownNatRefl p .zero := by
    simp only [StockAllTheoryDirect.knownTheory,StockTheoryNatCovKits.knownTheory,h.rule]
  rw [branch]
  unfold StockTheoryNatCovKits.knownNatRefl
  have accepted : ¬ (p.rule ≠ .eqRefl .nat (.num .zero) ∨ ¬ 1 < p.context.length) := by
    rw [h.rule,h.context]
    decide
  rw [ite_eq_right accepted]
  have port : StockTheoryRelationAdapters.physical p (.right 0)
      (neg (E.equality .nat (num (StockTheoryLeafEnvelope.nominal p.scope) .zero)
        (num (StockTheoryLeafEnvelope.nominal p.scope) .zero))) = some 0 := h.slot
  dsimp only
  rw [port,h.context,h.scope,h.goal]
  change ((StockNatMatrixCov.NatPair.solve 2 canonicalPair).bind
      (fun t => some (Reply.mk p (StockLogicalBase.embed t)))).map Reply.proof = canonicalMaterial
  unfold canonicalMaterial
  cases StockNatMatrixCov.NatPair.solve 2 canonicalPair <;> rfl

theorem providerAt {R : Root} {site : List Nat}
    {s : StockTheoryLeafEnvelope.Sealed R site} {K : Kit} {p : Reply} (h : construct s K = some p) :
    K s.request = some p := by
  unfold construct at h
  cases e : K s.request with
  | none => simp [e] at h
  | some b =>
    by_cases ok : StockTheoryLeafEnvelope.accept s b = true
    · exact congrArg some (by simpa [e,ok] using h)
    · simp [e,ok] at h

theorem materialCommitted {R : Root} {x : Option (Trial R 2)}
    (present : (x.bind Trial.commit).isSome = true)
    (profile : projectedBooked x = some commonProjected) :
    material x = canonicalMaterial := by
  cases actual : x.bind Trial.commit with
  | none => simp [actual] at present
  | some done =>
    have same := providerMaterial (projectedActual actual profile)
    have issued := providerAt done.install.result.selected
    change StockAllTheoryDirect.knownTheory done.atPort.held.leaf.request = _ at issued
    rw [issued] at same
    unfold material
    rw [actual]
    exact same

theorem sameLiteral : material ignoreBlocked = material forceRestored :=
  (materialCommitted StockLazyWeakId.Smoke.ignoreSucceeds bothInputs.1).trans
    (materialCommitted StockLazyWeakId.Smoke.restoreSucceeds bothInputs.2).symm

theorem stillDifferentDemand :
    (ignoreBlocked.map Trial.receipt, forceRestored.map Trial.receipt) =
      (some ([[1,0]],[[1,0]]),some ([[0,0]],[[0,0]])) :=
  by rw [ignore_exact,restore_exact]

theorem refusalAtLiveOnly :
    forceBlocked.map Trial.receipt = some ([[0,0]],[]) := force_exact

#print axioms sameLiteral
#print axioms stillDifferentDemand
end Actual

#print axioms Agreement.sameDemand
#print axioms offPrefix
#print axioms pull_prepared
#print axioms aliasLaw
#print axioms sameRoleThroughOneMorePull
end StockIndexedCutTree.Full.Graft.LazyNoninterference

