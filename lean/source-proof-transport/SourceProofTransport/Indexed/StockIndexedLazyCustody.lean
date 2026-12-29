import SourceProofTransport.Lazy.StockLazyRun
import SourceProofTransport.Indexed.StockIndexedLazyView
set_option autoImplicit false

/-! Actual, provider-free delayed state transitions: a selected child
retains its original handle and exact saved environment. No sibling is
queried by this checked prefix. -/
namespace StockIndexedCutTree.Full.Graft.LazyCustody

open RichGentzen RichGentzen.Signed
open StockIndexedCutTree (Role Row Frame Read ThinMap)
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (View Leaf Handle Shell HeadCache)
open StockLazyRun (Env Cmd Action Value Negative Demand next)
open StockIndexedCutTree.AndGate (read_ext readParent)
open StockReadyMath (liftRead)

theorem readTop {R : Root} {k : Nat} {C F : Frame} (x : Row)
    (g : Env R k C F) (a : Value R k C x.sign) :
    (Env.cons a g).read (Deferred.newest x) = a := by cases x; rfl

theorem readBelow {R : Root} {k : Nat} {C F : Frame} (x : Row)
    (g : Env R k C F) (a : Value R k C x.sign) {r : Role} {s : Signed}
    (d : Read F r s) : (Env.cons a g).read (liftRead d x) = g.read d := by
  cases d; rfl

theorem readPull {R : Root} {k : Nat} {C F D : Frame} (g : Env R k C F) (map : ThinMap F D)
    {r : Role} {s : Signed} (d : Read D r s) :
    (g.pull map).read d = g.read (readParent map d) := by
  induction map with
  | nil => have h := d.hit; simp at h
  | @cons a b F head tail ih =>
    rcases hs : d.slot with (_|i)
    · have hit := d.hit
      rw [hs] at hit
      have eq : (⟨a,b⟩ : Row) = ⟨r,s⟩ := Option.some.inj hit
      have er : a = r := congrArg Row.role eq
      have es : b = s := congrArg Row.sign eq
      subst r
      subst s
      have d0 : d = (⟨0,rfl⟩ : Read (⟨a,b⟩::F) a b) := read_ext _ _ hs
      rw [d0,Lookup.readParent_zero]
      rfl
    · have hit := d.hit
      rw [hs] at hit
      let q : Read F r s := ⟨i,hit⟩
      have d1 : d = liftRead q ⟨a,b⟩ := read_ext _ _ hs
      rw [d1,Lookup.readParent_succ]
      exact ih q

theorem readLift {R : Root} {k : Nat} {C F : Frame} (g : Env R k C F) (x : Row)
    {r : Role} {s : Signed} (d : Read F r s) : (g.lift x).read d = (g.read d).lift x := by
  cases g with
  | nil => have h := d.hit; simp at h
  | @cons row F a tail =>
    rcases hs : d.slot with (_|i)
    · have hit := d.hit
      rw [hs] at hit
      have eq : row = ⟨r,s⟩ := Option.some.inj hit
      cases eq
      have d0 : d = (⟨0,rfl⟩ : Read (⟨r,s⟩::F) r s) := read_ext _ _ hs
      rw [d0]
      rfl
    · have hit := d.hit
      rw [hs] at hit
      let q : Read F r s := ⟨i,hit⟩
      have d1 : d = liftRead q row := read_ext _ _ hs
      rw [d1]
      exact readLift tail x q
termination_by structural g

theorem readLiftPull {R : Root} {k : Nat} {C F D : Frame}
    (g : Env R k C F) (x : Row) (map : ThinMap F D)
    {r : Role} {s : Signed} (d : Read D r s) :
    ((g.lift x).pull map).read d = ((g.pull map).read d).lift x := by
  rw [readPull,readPull,readLift]

theorem selectedOwner {C : Frame} {a : E} (q : Negative C a) : q.selected.owner = q.owner := by
  cases q <;> rfl

/-- The actual Class suspension stores the same handle over a lifted
capture. The runtime binder row and the descriptor source binder stack
are separate data; this is not an invented Fresh action in the Class core. -/
theorem delayLift {R : Root} {k : Nat} {C F : Frame} {r : Role} {a : E}
    (v : View R k (⟨r,neg a⟩::F)) (g : Env R k C F) (row : Row) :
    (Value.delay v g).lift row = .delay v (g.lift row) := rfl

theorem cutStart {R : Root} {k : Nat} {C F : Frame} {l r : Role} {a : E}
    (hk : 1 < k) (wf : a.kind k [] = some .fm) (L : View R k (⟨l,neg a⟩::F))
    (K : View R k (⟨r,pos a⟩::F)) (g : Env R k C F) :
    next hk (.shell (.cut a l r wf L K) g) =
      .go (.pull K (.cons (.delay L g) g)) := rfl


theorem cutRightParked {R : Root} {k : Nat} {C F : Frame} {l r : Role} {a : E}
    (hk : 1 < k) (wf : a.kind k [] = some .fm)
    (L : View R k (⟨l,neg a⟩::F)) (K : View R k (⟨r,pos a⟩::F)) (g : Env R k C F)
    {owner : StockLazyShellLocal.Origin R} (right : LazyView.BranchAt owner 1 K) :
    ∃ d : Read K.canonical r (pos a),
      next hk (.shell (.cut a l r wf L K) g) =
        .go (.pull K (.cons (.delay L g) g)) ∧
      next hk (.pull K (.cons (.delay L g) g)) =
        .go (.source K.h ((Env.cons (.delay L g) g).pull K.pull)) ∧
      ((Env.cons (.delay L g) g).pull K.pull).read d = .delay L g := by
  obtain ⟨d,_,_,_,pos⟩ := right
  refine ⟨d,rfl,rfl,?_⟩
  rw [readPull,pos]
  rfl

theorem forceSelected {R : Root} {k : Nat} {C F : Frame} {r : Role} {a : E}
    (hk : 1 < k) (v : View R k (⟨r,neg a⟩::F)) (g : Env R k C F) (q : Negative C a) :
    next hk (.play (.delay v g) q) =
      .go (.pull v (.cons (.negative q.selected) g)) := rfl

theorem pullSelected {R : Root} {k : Nat} {C F : Frame}
    (hk : 1 < k) (v : View R k F) (g : Env R k C F) :
    next hk (.pull v g) = .go (.source v.h (g.pull v.pull)) := rfl

theorem exactFront {R : Root} {k : Nat} {C F : Frame} {a : E} {r : Role}
    (v : View R k (⟨r,neg a⟩::F)) (g : Env R k C F) (q : Negative C a)
    (read : Read v.canonical r (neg a))
    (whereAt : readParent v.pull read = Deferred.newest ⟨r,neg a⟩) :
    ((Env.cons (.negative q.selected) g).pull v.pull).read read = .negative q.selected := by
  rw [readPull,whereAt]
  rfl

theorem exactSaved {R : Root} {k : Nat} {C F : Frame} {a : E} {r old : Role} {m : Signed}
    (v : View R k (⟨r,neg a⟩::F)) (g : Env R k C F) (q : Negative C a)
    (d : Read v.canonical old m) (captured : Read F old m)
    (whereAt : readParent v.pull d = liftRead captured ⟨r,neg a⟩) :
    ((Env.cons (.negative q.selected) g).pull v.pull).read d = g.read captured := by
  rw [readPull,whereAt,readBelow]

theorem sourceRequest {R : Root} {k : Nat} {C F : Frame} (h : Handle R k F)
    (g : Env R k C F) (ready : Leaf h) (hk : 1 < k)
    (noShell : StockLazyRun.getCache h = none) (booked : Leaf.prepare h = some ready) :
    next hk (.source h g) = .request ⟨F,h,ready,g⟩ := by
  simp only [StockLazyRun.next,noShell,booked]


inductive Mark where
  | reveal
  | go
  | left
  | right
  deriving DecidableEq, Repr

abbrev Live (R : Root) (k : Nat) := Σ C : Frame, Cmd R k C

/-- Only genuine advances appear in a proper prefix. Merely offering the
other suspended branch is not a request, an evaluation, or an installed
artifact. -/
inductive Advance {R : Root} {k : Nat} (hk : 1 < k) : Live R k → Mark → Live R k → Prop where
  | reveal {C : Frame} {a b : Cmd R k C} :
      next hk a = .reveal b → Advance hk ⟨C,a⟩ .reveal ⟨C,b⟩
  | go {C : Frame} {a b : Cmd R k C} :
      next hk a = .go b → Advance hk ⟨C,a⟩ .go ⟨C,b⟩
  | left {C : Frame} {a : Cmd R k C} {b c : E} {x y f : Role}
      {h : Read C f (neg (.conj b c))} {L : Cmd R k (⟨x,neg b⟩::C)}
      {Q : Cmd R k (⟨y,neg c⟩::C)} :
      next hk a = .andF b c x y h L Q → Advance hk ⟨C,a⟩ .left ⟨_,L⟩
  | right {C : Frame} {a : Cmd R k C} {b c : E} {x y f : Role}
      {h : Read C f (neg (.conj b c))} {L : Cmd R k (⟨x,neg b⟩::C)}
      {Q : Cmd R k (⟨y,neg c⟩::C)} :
      next hk a = .andF b c x y h L Q → Advance hk ⟨C,a⟩ .right ⟨_,Q⟩

inductive Prefix {R : Root} {k : Nat} (hk : 1 < k) :
    Live R k → List Mark → Live R k → Prop where
  | endAt (a : Live R k) : Prefix hk a [] a
  | nextAt {a b c : Live R k} {label : Mark} {rest : List Mark} :
      Advance hk a label b → Prefix hk b rest c → Prefix hk a (label::rest) c

theorem Advance.noPrematureRequest {R : Root} {k : Nat} {hk : 1 < k}
    {C : Frame} {a : Cmd R k C} {mark : Mark} {b : Live R k}
    (e : Advance hk ⟨C,a⟩ mark b) (req : Demand R k C) : next hk a ≠ .request req := by
  cases e with
  | reveal h | go h | left h | right h => rw [h]; intro no; cases no

def leftIntro {R : Root} {k : Nat} {C F : Frame} {a b : E} {f : Role}
    (h : Read F f (neg (.conj a b))) (g : Env R k C F) : Row :=
  ⟨StockReadyAll.newRole C (StockLazyRun.negativeAt (g.read h)).owner.1 0,neg a⟩

def leftCapture {R : Root} {k : Nat} {C F : Frame} {a b : E} {l f : Role}
    (h : Read F f (neg (.conj a b))) (g : Env R k C F) :
    Env R k (leftIntro h g::C) (⟨l,neg a⟩::F) :=
  .cons (.negative (.returned ⟨0,rfl⟩)) (g.lift (leftIntro h g))

/-- The exact chosen lazy AndR shell has these four real advances. Its
unselected right handle occurs only in the preceding delayed pair.
There is no demand (and hence no provider invocation) on these edges. -/
theorem chooseLeft {R : Root} {k : Nat} {C F : Frame} {a b : E} {l r f : Role}
    (hk : 1 < k) (h : Read F f (neg (.conj a b)))
    (L : View R k (⟨l,neg a⟩::F)) (Q : View R k (⟨r,neg b⟩::F)) (g : Env R k C F) :
    Prefix hk ⟨C,.shell (.andF a b l r h L Q) g⟩ [.go,.left,.go,.go]
      ⟨leftIntro h g::C,.source L.h ((leftCapture h g).pull L.pull)⟩ :=
  .nextAt (.go rfl) (.nextAt (.left rfl) (.nextAt (.go rfl) (.nextAt (.go rfl) (.endAt _))))

theorem exactLeftRead {R : Root} {k : Nat} {C F : Frame} {a b : E} {l f : Role}
    (h : Read F f (neg (.conj a b))) (L : View R k (⟨l,neg a⟩::F)) (g : Env R k C F)
    (d : Read L.canonical l (neg a)) (newest : readParent L.pull d = Deferred.newest ⟨l,neg a⟩) :
    (((leftCapture h g).pull L.pull).read d) = .negative (.returned ⟨0,rfl⟩) := by
  rw [readPull,newest]
  rfl

theorem exactLeftSaved {R : Root} {k : Nat} {C F : Frame} {a b : E} {l f old : Role}
    {s : Signed} (h : Read F f (neg (.conj a b))) (L : View R k (⟨l,neg a⟩::F))
    (g : Env R k C F) (d : Read L.canonical old s) (origin : Read F old s)
    (route : readParent L.pull d = liftRead origin ⟨l,neg a⟩) :
    (((leftCapture h g).pull L.pull).read d) = (g.read origin).lift (leftIntro h g) := by
  rw [readPull,route]
  change (g.lift (leftIntro h g)).read origin = _
  exact readLift g _ origin

theorem leftRequest {R : Root} {k : Nat} {C F : Frame} {a b : E} {l r f : Role}
    (hk : 1 < k) (h : Read F f (neg (.conj a b)))
    (L : View R k (⟨l,neg a⟩::F)) (Q : View R k (⟨r,neg b⟩::F)) (g : Env R k C F)
    (ready : Leaf L.h) (isLeaf : StockLazyRun.getCache L.h = none)
    (prepared : Leaf.prepare L.h = some ready) :
    let j : Cmd R k (leftIntro h g::C) := .source L.h ((leftCapture h g).pull L.pull)
    Prefix hk ⟨C,.shell (.andF a b l r h L Q) g⟩ [.go,.left,.go,.go] ⟨_,j⟩ ∧
      next hk j = .request ⟨_,L.h,ready,(leftCapture h g).pull L.pull⟩ :=
  ⟨chooseLeft hk h L Q g,sourceRequest L.h _ ready hk isLeaf prepared⟩


def advanceResult {R : Root} {k : Nat} (hk : 1 < k) (wanted : Mark) :
    Live R k → Option (Live R k)
  | ⟨C,j⟩ =>
    match wanted,next hk j with
    | .reveal,.reveal j | .go,.go j => some ⟨C,j⟩
    | .left,.andF _ _ _ _ _ L _ => some ⟨_,L⟩
    | .right,.andF _ _ _ _ _ _ Q => some ⟨_,Q⟩
    | _,_ => none

def follow {R : Root} {k : Nat} (hk : 1 < k) :
    List Mark → Live R k → Option (Live R k)
  | [],j => some j
  | mark::tail,j => (advanceResult hk mark j).bind (follow hk tail)

theorem advance_eq {R : Root} {k : Nat} {hk : 1 < k} {a b : Live R k}
    {mark : Mark} (p : Advance hk a mark b) : advanceResult hk mark a = some b := by
  cases p with
  | reveal e | go e | left e | right e =>
    simp only [advanceResult,e]

theorem follow_eq {R : Root} {k : Nat} {hk : 1 < k} {a b : Live R k}
    {marks : List Mark} (p : Prefix hk a marks b) : follow hk marks a = some b := by
  induction p with
  | endAt => rfl
  | nextAt p _ ih => simpa only [follow,advance_eq p,Option.bind_some] using ih


theorem advance_sound {R : Root} {k : Nat} {hk : 1 < k} {a b : Live R k}
    {mark : Mark} (e : advanceResult hk mark a = some b) : Advance hk a mark b := by
  obtain ⟨C,j⟩ := a
  cases mark <;> cases hs : next hk j <;> simp only [advanceResult,hs,Option.some.injEq,
    reduceCtorEq] at e
  · subst b; exact .reveal hs
  · subst b; exact .go hs
  · subst b; exact .left hs
  · subst b; exact .right hs

theorem follow_sound {R : Root} {k : Nat} {hk : 1 < k} {a b : Live R k}
    {marks : List Mark} (p : follow hk marks a = some b) : Prefix hk a marks b := by
  induction marks generalizing a with
  | nil =>
    have e := Option.some.inj p
    subst b
    exact .endAt _
  | cons tag tail ih =>
    cases e : advanceResult hk tag a with
    | none => simp [follow,e] at p
    | some mid =>
      have h : follow hk tail mid = some b := by simpa [follow,e] using p
      exact .nextAt (advance_sound e) (ih h)

def requestNow {R : Root} {k : Nat} (hk : 1 < k) (j : Live R k) :
    Option (Σ C : Frame, Demand R k C) :=
  match next hk j.2 with
  | .request d => some ⟨j.1,d⟩
  | _ => none

namespace Actual
open StockLazyShellLocal.Smoke (andRoot andH andActual andRole a ea leftFrame
  leftHeld leftBooked leftPending)
open StockIndexedCutTree.Full.Graft.LazyView.Fixture (actualLeftView)

def base : Frame := [⟨andRole,neg (.conj ea ea)⟩]
def focus : Read base andRole (neg (.conj ea ea)) := ⟨0,rfl⟩
def initial : Env andRoot 2 base base := Env.seed base
def caller : Row := leftIntro focus initial
def leftFrameEnv : Env andRoot 2 (caller::base) leftFrame :=
  (leftCapture focus initial).pull actualLeftView.pull
def pending : Demand andRoot 2 (caller::base) := ⟨leftFrame,leftHeld,leftBooked,leftFrameEnv⟩
def start : Live andRoot 2 := ⟨base,StockLazyRun.start andH⟩
def leftMarks : List Mark := [.reveal,.go,.left,.go,.go]

theorem openExact : follow (by decide) leftMarks start =
    some ⟨caller::base,.source leftHeld leftFrameEnv⟩ := rfl

theorem actualPrefix : Prefix (by decide) start leftMarks ⟨caller::base,.source leftHeld leftFrameEnv⟩ :=
  follow_sound openExact

theorem selectedRequest :
    ((follow (by decide) leftMarks start).bind (requestNow (by decide))) =
      some ⟨caller::base,pending⟩ := rfl

theorem exactPendingOwner :
    pending.h.source.path = [0] ∧ pending.h.source.cursor.targetPath = [0,0] ∧
    pending.h.source.cursor.binders = [] ∧
    pending.env.read (⟨0,rfl⟩ : Read leftFrame
      (StockLazyShellLocal.edgeRole [] base 0) (neg ea)) = .negative (.returned ⟨0,rfl⟩) :=
  ⟨rfl,rfl,rfl,rfl⟩

def served := pending.leaf.serveNat leftPending

theorem servedSelected :
    served.reply.proof.audit 2 (StockIndexedCutTree.bracket pending.frame) = true ∧
      served.code.erase = served.reply.proof :=
  ⟨(pending.leaf.serveNat_exact leftPending).2,(pending.leaf.serveNat_exact leftPending).1⟩

/-- Resume precisely the served, selected command with the captured
pending environment. The general Class eager function is only an
optional interpretation of surviving delayed values. -/
def resume (realize : StockLazyRun.Realization andRoot 2) :
    StockReadyAll.Cmd 2 (caller::base) :=
  .exec served.code (pending.env.eager realize)

theorem actual_resume_does_not_use_provider_lookup
    (x y : StockLazyRun.Realization andRoot 2) : resume x = resume y := rfl

#print axioms openExact
#print axioms selectedRequest
#print axioms exactPendingOwner
#print axioms servedSelected
#print axioms actual_resume_does_not_use_provider_lookup
end Actual

#print axioms cutRightParked
#print axioms follow_sound
#print axioms Advance.noPrematureRequest
#print axioms chooseLeft
#print axioms exactLeftRead
#print axioms exactLeftSaved
#print axioms leftRequest
#print axioms readPull
#print axioms readLiftPull
#print axioms exactFront
#print axioms exactSaved
#print axioms sourceRequest
end StockIndexedCutTree.Full.Graft.LazyCustody

