import SourceProofTransport.Indexed.StockIndexedUnifiedPlayCustody
import SourceProofTransport.Lazy.StockLazyUnifiedFront
import SourceProofTransport.Indexed.StockIndexedNegativeObservation

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedFrontend23
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle Leaf rootHandle)
open StockLazyUnifiedCell (Env)
open StockLazyUnifiedFront (Code Head Pending Result next sourceScopes)
open StockIndexedUnifiedObservation (Mount Detector)
open StockIndexedNegativeObservation (Key Reply)
open TypedPartialObservation

/-- Immutable original source, if there is one.
A supplied ready proof does not acquire one merely by painting. -/
def Code.origin {R : Root} {k : Nat} {F : Frame} : Code R k F → Option (Key R k)
  | .authored h => some ⟨F,h⟩
  | .view v => some ⟨v.canonical,v.h⟩
  | .recipe r => some r.source
  | .sleeve .. | .fork .. | .guard _ | .ready _ => none
  | .paint _ code => Code.origin code
  | .cast _ code => Code.origin code

theorem sourceScopesKeepOrigin {R : Root} {k : Nat} :
    StockIndexedUnifiedPlayCustody.StampLaw (sourceScopes R k) (@Code.origin R k) := by
  constructor <;> intros <;> rfl

def Pending.key {R : Root} {k : Nat} {C : Frame} (p : Pending R k C) : Key R k :=
  ⟨p.original,p.h⟩

def Head.key {R : Root} {k : Nat} {F : Frame} : Head R k F → Option (Key R k)
  | .demand (F:=D) (u:=u) _ _ => some ⟨D,u⟩
  | _ => none

theorem paintHeadKey {R : Root} {k : Nat} {F : Frame} (h : Head R k F) (r : StockScopeReady.Ren k) :
    Head.key (h.paint r) = Head.key h := by cases h <;> rfl

theorem castHeadKey {R : Root} {k : Nat} {F D : Frame} (h : Head R k F) (e : F = D) :
    Head.key (h.cast e) = Head.key h := by cases e; cases h <;> rfl

theorem generatedHasNoLeaf {R : Root} {k : Nat} {F : Frame}
    (c : Code R k F) (h : Head R k F) (found : StockLazyUnifiedFront.generatedHead c = some h) :
    Head.key h = none := by
  cases c <;> try contradiction
  all_goals cases Option.some.inj found; rfl

theorem planHasNoLeaf {R : Root} {k : Nat} {F : Frame} (h : Handle R k F) (r : Head R k F)
    (selected : StockLazyUnifiedFront.selectPlan h = some r) : Head.key r = none := by
  unfold StockLazyUnifiedFront.selectPlan at selected
  cases p : StockLazyLogicalPlan.prepare h with
  | none => simp [p] at selected
  | some prepared =>
    cases out : StockLazyUnifiedFront.fromPlan prepared with
    | none => simp [p,out] at selected
    | some q => exact generatedHasNoLeaf q r (by simpa [p,out] using selected)

theorem originalDemandKey {R : Root} {k : Nat} {F : Frame} (hk : 1 < k) (h : Handle R k F)
    (x : Key R k) (d : Head.key (StockLazyUnifiedFront.originalHead hk h) = some x) :
    x = ⟨F,h⟩ := by
  unfold StockLazyUnifiedFront.originalHead at d
  split at d <;> try contradiction
  split at d <;> try contradiction
  split at d
  · exact (Option.some.inj d).symm
  · split at d
    · rename_i h' ok
      rw [planHasNoLeaf h h' ok] at d
      contradiction
    · contradiction

theorem revealDemandOrigin {R : Root} {k : Nat} {F : Frame} (hk : 1 < k) (c : Code R k F)
    (q : Key R k) (h : Head.key (StockLazyUnifiedFront.revealHead hk c) = some q) :
    Code.origin c = some q := by
  induction c with
  | authored source =>
    have e := originalDemandKey hk source q h
    cases e
    rfl
  | view v => contradiction
  | recipe r => contradiction
  | sleeve s t ih => contradiction
  | fork a b l r h p q ih jh => contradiction
  | guard g => contradiction
  | ready t => contradiction
  | paint r c ih =>
    apply ih
    simpa only [StockLazyUnifiedFront.revealHead,paintHeadKey] using h
  | cast ex c ih =>
    apply ih
    simpa only [StockLazyUnifiedFront.revealHead,castHeadKey] using h

def IsActual {R : Root} {k : Nat} (hk : 1 < k) (m : Mount (Code R k) k) (q : Key R k) : Prop :=
  ∃ p : Pending R k m.ambient,
    next hk (.exec m.code m.held) = .pending p ∧ Pending.key p = q

def detect {R : Root} {k : Nat} (hk : 1 < k) : Detector (Code R k) k (IsActual (R:=R) hk) :=
  fun m => match found : next hk (.exec m.code m.held) with
  | .pending p => some ⟨Pending.key p,⟨p,found,rfl⟩⟩
  | _ => none

theorem pendingOwnsSource {R : Root} {k : Nat} (hk : 1 < k) (m : Mount (Code R k) k)
    (p : Pending R k m.ambient) (found : next hk (.exec m.code m.held) = .pending p) :
    Code.origin m.code = some (Pending.key p) ∧ p.live = m.lexical ∧ HEq p.env m.held := by
  cases hh : StockLazyUnifiedFront.revealHead hk m.code with
  | rule h => simp [next,hh] at found
  | ident l r => simp [next,hh] at found
  | uncompiled h p => simp [next,hh] at found
  | guard h p => simp [next,hh] at found
  | demand q portal =>
    simp only [next,hh,Result.pending.injEq] at found
    subst p
    refine ⟨revealDemandOrigin hk m.code _ ?_,rfl,HEq.rfl⟩
    rw [hh]
    rfl

theorem detectOriginal {R : Root} {k : Nat} (hk : 1 < k) (m : Mount (Code R k) k)
    (q : {q : Key R k // IsActual hk m q}) (_h : detect hk m = some q) :
    Code.origin m.code = some q.val := by
  obtain ⟨p,e,k⟩ := q.property
  exact k ▸ (pendingOwnsSource hk m p e).1

/-- Typed publication installs only the exact original suspended leaf
and retains the same scope mount and whole environment without running
or eagerly realizing any sibling. Dynamic quota remains separate. -/
def resume {R : Root} {k : Nat} {C : Frame} (p : Pending R k C)
    (r : Reply (Pending.key p)) :
    StockLazyUnifiedCommand.Cmd (Code R k) k C := .exec (p.mount.install (.ready r)) p.env

theorem preservesPublishedCapture {R : Root} {k : Nat} {C : Frame} (p : Pending R k C)
    (r : Reply (Pending.key p)) :
    StockIndexedUnifiedObservation.fromCmd (resume p r) =
      some ⟨C,p.live,p.mount.install (.ready r),p.env⟩ := rfl

theorem paintedPendingExactly {R : Root} {k : Nat} {C F D : Frame} (hk : 1 < k)
    (code : Code R k F) (ρ : StockScopeReady.Ren k) (old : Handle R k D)
    (leaf : Leaf old) (mount : StockLazyUnifiedFront.Mount k D F)
    (authored : StockLazyUnifiedFront.revealHead hk code = .demand leaf mount)
    (live : Env (Code R k) k C (StockScopeReady.mapFrame ρ F)) :
    next hk (.exec (.paint ρ code) live) =
      .pending ⟨D,StockScopeReady.mapFrame ρ F,old,leaf,.paint ρ mount,live⟩ := by
  simp only [next,StockLazyUnifiedFront.revealHead,authored,StockLazyUnifiedFront.Head.paint]

theorem castPendingExactly {R : Root} {k : Nat} {C F G D : Frame} (hk : 1 < k)
    (code : Code R k F) (scope : F = G) (old : Handle R k D)
    (leaf : Leaf old) (mount : StockLazyUnifiedFront.Mount k D F)
    (authored : StockLazyUnifiedFront.revealHead hk code = .demand leaf mount)
    (live : Env (Code R k) k C G) :
    next hk (.exec (.cast scope code) live) =
      .pending ⟨D,G,old,leaf,.cast scope mount,live⟩ := by
  simp only [next,StockLazyUnifiedFront.revealHead,authored,StockLazyUnifiedFront.Head.cast]

namespace Smoke
def proof : Pf := .eqRefl .nat (.num .zero)
def root : Root := ⟨Ctx.empty 2,proof⟩
def seq : Z3Source.Seq := ⟨[],[.eq .nat (.num .zero) (.num .zero)]⟩
def start := rootHandle root seq rfl (by decide)

def actual : Option (Site × Nat × Bool) := do
  let state := StockLazyUnifiedFront.seed start
  let mount ← StockIndexedUnifiedObservation.fromCmd state
  let q ← detect (by decide) mount
  let report := run (fun _ => none : Valuation (Reply (R:=root) (k:=2)))
    (StockIndexedUnifiedObservation.askSelected (detect (by decide)) (some mount))
  let mark := match report.out with
    | .pending _ _ => true
    | .complete _ => false
  return (q.val.2.source.path,report.support.length,mark)

#guard actual == some ([],0,true)

def twin : Root := ⟨Ctx.empty 2,.andR proof proof⟩
def formula : Fm := .eq .nat (.num .zero) (.num .zero)
def twinSeq : Z3Source.Seq := ⟨[],[.and formula formula]⟩
def twinStart := rootHandle twin twinSeq rfl (by decide)

def one {C : Frame} (j : StockLazyUnifiedCommand.Cmd (Code twin 2) 2 C) :
    Option (StockLazyUnifiedCommand.Cmd (Code twin 2) 2 C) :=
  match next (by decide) j with
  | .act (.go q) => some q
  | _ => none

def enterChild {C : Frame} (j : StockLazyUnifiedCommand.Cmd (Code twin 2) 2 C) : Option (Mount (Code twin 2) 2) := do
  let a ← one j
  let b ← one a
  StockIndexedUnifiedObservation.fromCmd b

def twinChild (right : Bool) : Option (Mount (Code twin 2) 2) := do
  let x ← one (StockLazyUnifiedFront.seed twinStart)
  match next (by decide) x with
  | .act (.andF _ _ _ _ _ l r) =>
    if right then enterChild r else enterChild l
  | _ => none

def twinRecord (right : Bool) : Option (Site × Site × Bool × Nat) := do
  let m ← twinChild right
  let orig ← Code.origin m.code
  let selected ← detect (by decide) m
  let held := run (fun _ => none : Valuation (Reply (R:=twin) (k:=2)))
    (StockIndexedUnifiedObservation.askSelected (detect (by decide)) (some m))
  let waiting := match held.out with
    | .pending _ _ => true
    | _ => false
  return (orig.2.source.path,selected.val.2.source.path,waiting,held.support.length)

#guard twinRecord false == some ([0],[0],true,0)
#guard twinRecord true == some ([1],[1],true,0)
end Smoke

#print axioms sourceScopesKeepOrigin
#print axioms pendingOwnsSource
#print axioms detectOriginal
#print axioms preservesPublishedCapture
#print axioms paintedPendingExactly
#print axioms castPendingExactly
end StockIndexedUnifiedFrontend23
