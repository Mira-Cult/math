import SourceProofTransport.Lazy.StockLazyLogicalPlan

set_option warningAsError true

namespace StockLazyLogicalExec
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal StockLazyLogicalPlan
open StockCanonicalArc (Op Hop Wanted)

/-- Exact proof code for one checked ordered goal, not a normalized proof
or a computed provider result. -/
structure Checked (k : Nat) (C : Frame) where
  literal : CutTree
  check : literal.check k (bracket C) = true

def opposite (o : Op) : Option Signed :=
  match o with
  | .cutL a => some (pos a)
  | .cutR a => some (neg a)
  | .andF1 _ b => some (neg b)
  | .andF2 a _ => some (neg a)
  | _ => none

/-- The other arm of a real binary node stays typed and pending. No
operation of this type initializes its material. -/
def Other (k : Nat) (C : Frame) (o : Op) : Type :=
  match opposite o with
  | none => Unit
  | some s => {p : CutTree // p.check k (s::bracket C) = true}

theorem principal_mem {k : Nat} {site : Site} {tag : Nat} {F : Frame} {h : Hop}
    (p : PaidHop k site tag F h) {m : Signed} (e : h.op.principal = some m) :
    m ∈ bracket F := by
  cases p.focus with
  | free _ no => simp [no] at e
  | found _ side _ _ sign rd _ =>
    have mEq := Option.some.inj (sign.symm.trans e)
    exact mEq ▸ rd.mem

def Active (k : Nat) (site : Site) (tag : Nat) (F : Frame) (h : Hop) : Type :=
  Checked k (makeRows site F tag (Op.added h.op)++F)

theorem Active.exact {k : Nat} {site : Site} {tag : Nat} {F : Frame} {h : Hop}
    (v : Active k site tag F h) :
    v.literal.check k (Op.added h.op ++ bracket F) = true := by
  have ready := v.check
  rw [bracketApp,makeRows_bracket] at ready
  exact ready

/-- Every supported focused operation advances the same kind of typed
work item and exposes a checked continuation. Binary cases require the
independently paid sibling when they eventually rebuild, not at reveal. -/
def rebuild {k : Nat} {site : Site} {tag : Nat} {F : Frame} {h : Hop}
    (p : PaidHop k site tag F h) (v : Active k site tag F h) (other : Other k F h.op) :
    Checked k F := by
  rcases h with ⟨op,atSlot⟩
  have vp := v.exact
  have w := p.constraint
  cases op with
  | cutL a =>
    exact ⟨.cut a v.literal other.val,by
      simp [CutTree.check, Op.localOK, Op.added] at vp w ⊢
      exact ⟨⟨w,vp⟩,other.property⟩⟩
  | cutR a =>
    exact ⟨.cut a other.val v.literal,by
      simp [CutTree.check, Op.localOK, Op.added] at vp w ⊢
      exact ⟨⟨w,other.property⟩,vp⟩⟩
  | notT a =>
    have f := principal_mem p (m:=pos (.neg a)) rfl
    exact ⟨.notT a v.literal,by
      simp [Op.added] at vp
      simp [CutTree.check,f,vp]⟩
  | notF a =>
    have f := principal_mem p (m:=neg (.neg a)) rfl
    exact ⟨.notF a v.literal,by
      simp [Op.added] at vp
      simp [CutTree.check,f,vp]⟩
  | andT a b =>
    have f := principal_mem p (m:=pos (.conj a b)) rfl
    exact ⟨.andT a b v.literal,by
      simp [Op.added] at vp
      simp [CutTree.check,f,vp]⟩
  | andF1 a b =>
    have f := principal_mem p (m:=neg (.conj a b)) rfl
    exact ⟨.andF a b v.literal other.val,by
      simp [Op.added] at vp
      simp [CutTree.check,f,vp,other.property]⟩
  | andF2 a b =>
    have f := principal_mem p (m:=neg (.conj a b)) rfl
    exact ⟨.andF a b other.val v.literal,by
      simp [Op.added] at vp
      simp [CutTree.check,f,vp,other.property]⟩
  | allT s a t =>
    have f := principal_mem p (m:=pos (.all s a)) rfl
    exact ⟨.allT s a t v.literal,by
      simp [Op.added] at vp
      simp [Op.localOK] at w
      simpa [CutTree.check,f,vp] using w⟩
  | fresh s a n =>
    have f := principal_mem p (m:=neg (.all s a)) rfl
    exact ⟨.fresh s a n v.literal,by
      simp [Op.added] at vp
      simp [Op.localOK] at w
      simpa [CutTree.check,f,vp] using w⟩

/-- A payable zipper over the selected typed path. The input stage stores
only an authored Walk and its source body; no forced sibling supplier. -/
structure State (R : Root) (k : Nat) (site : Site) (tag : Nat) (F : Frame) where
  roof : Frame
  hops : List Hop
  left : Walk k site tag F hops roof
  body : View R k roof

inductive Result (R : Root) (k : Nat) (site : Site) (tag : Nat) (F : Frame) where
  | atBody : View R k F → Result R k site tag F
  | advance {h : Hop} : PaidHop k site tag F h →
      State R k site (tag+1) (makeRows site F tag (Op.added h.op)++F) →
      Result R k site tag F

def state {R : Root} {k : Nat} {F : Frame} {p : Handle R k F} {w : Wanted} (r : Route R k F p w) :
    State R k p.source.path 0 F :=
  ⟨r.roof,w.reads,r.trace,r.view⟩

def step {R : Root} {k : Nat} {site : Site} {tag : Nat} {F : Frame}
    (s : State R k site tag F) : Result R k site tag F :=
  match s with
  | ⟨_,_,.done,v⟩ => .atBody v
  | ⟨_,_,.more ready rest,v⟩ => .advance ready ⟨_,_,rest,v⟩

theorem progressExact {R : Root} {k : Nat} {site : Site} {tag : Nat} {F : Frame}
    (s : State R k site tag F) :
    match step s with
    | .atBody h => s.hops = [] ∧ h.h.source = s.body.h.source
    | .advance _ x => x.hops.length + 1 = s.hops.length ∧
      x.body.h.source = s.body.h.source := by
  rcases s with ⟨r,hs,path,body⟩
  cases path <;> simp [step]

def remaining {R : Root} {k : Nat} {site : Site} {tag : Nat} {F : Frame}
    (s : State R k site tag F) : Nat := s.hops.length

/-- Total exact local walk on the finite checked stencil; the child is
still not run. The final two independent coordinates are source and view. -/
def follow {R : Root} {k : Nat} {site : Site} {tag : Nat} {F D : Frame} {hs : List Hop}
    (w : Walk k site tag F hs D) (v : View R k D) : View R k D × List Op :=
  match w with
  | .done => (v,[])
  | @Walk.more _ _ _ _ _ h _ _ rest =>
    let prev := follow rest v
    (prev.1,h.op::prev.2)
termination_by structural w

theorem follow_exact {R : Root} {k : Nat} {site : Site} {tag : Nat} {F D : Frame} {hs : List Hop}
    (w : Walk k site tag F hs D) (v : View R k D) :
    follow w v = (v,hs.map Hop.op) := by
  induction w <;> simp_all [follow]

#print axioms rebuild
#print axioms step
end StockLazyLogicalExec
namespace StockLazyLogicalExec
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal StockLazyLogicalPlan
open StockCanonicalArc (Op Hop)

structure Located (R : Root) (k : Nat) where
  frame : Frame
  child : Handle R k frame
  trail : List Op
  lens : List Nat

def followBody {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    (s : SealedHead R k F u) (i : Nat) : Option (Located R k) := do
  let ⟨_,r⟩ ← s.suspended.choose i
  let selected := follow r.trace r.view
  pure ⟨selected.1.canonical,selected.1.h,selected.2,routeIndices selected.1.pull⟩

def Route.exactGoal {R : Root} {k : Nat} {F : Frame} {u : Handle R k F} {w : StockCanonicalArc.Wanted}
    (r : Route R k F u w) (proof : Checked k r.view.canonical) :
    Checked k r.roof :=
  ⟨.thin (bracket r.view.canonical) proof.literal,by
     have rows : (bracket r.view.canonical).all
          (fun a => decide (a ∈ bracket r.roof)) = true :=
       List.all_eq_true.mpr (fun _ mem => decide_eq_true (r.view.pull.subset mem))
     simp only [CutTree.check,rows,proof.check,Bool.true_and]⟩

namespace HigherScope
open StockLazyLogicalPlan.Smoke

def raisedExist : Root := ⟨Ctx.empty 2,
  .allR s existential ⟨[],[]⟩ (.exR s matrix (x 0) (proofTheta 0))⟩
def raisedExistHeader : Z3Source.Seq := ⟨[],[.all s existential]⟩
def raisedExistH := rootHandle raisedExist raisedExistHeader rfl (by decide)

def raisedAll : Root := ⟨Ctx.empty 2,
  .allR s (.imp (.all s matrix) (matrix.subst s 0 (x 0))) ⟨[],[]⟩
    (.impR (.allL s matrix (x 0) (.id (matrix.subst s 0 (x 0)))))⟩
def raisedAllHeader : Z3Source.Seq := ⟨[],[.all s (.imp (.all s matrix) (matrix.subst s 0 (x 0))) ]⟩
def raisedAllH := rootHandle raisedAll raisedAllHeader rfl (by decide)

def exUnder : Option (Located raisedExist 2) := do
  let first ← prepare raisedExistH
  followBody first 0

def allUnder : Option (Located raisedAll 2) := do
  let first ← prepare raisedAllH
  let imp ← followBody first 0
  let next ← prepare imp.child
  followBody next 0

structure CapturedWitness where
  issue : Site
  originalArg : Tm
  opened : E
  scopes : List StockLogicalInput23.Eigen
  bodyPath : Site
  actualWitnesses : List E
  guardBasis : StockLogicalInput23.GuardBasis
  deriving DecidableEq, Repr

def witnessOp : Op → Option E
  | .allT _ _ t => some t
  | _ => none

def inspect {R : Root} {k : Nat} (u : Located R k) : Option CapturedWitness := do
  let h ← prepare u.child
  let g ← h.guardAperture
  let body ← followBody h 0
  let guard ← h.select none
  let (which,_) ← guard.serve StockLogicalInput23.noKit
  pure ⟨g.source.issuer,g.source.witness,g.source.object,g.source.current,body.child.source.path,
    body.trail.filterMap witnessOp,which⟩

/-- The actual chosen arg is the witnessed outer X even below the inner
same-sort Y. Both demands use the genuine installed guard variable and
the branch's independently reconstructed scope. -/
theorem exUsesCaptured :
    exUnder.bind inspect =
      some ⟨[0],x 0,.p 1 0,[⟨[],s,0⟩],[0,0],[.p 1 0],.variable ⟨s,0⟩ 4⟩ := by
  decide

theorem allUsesCaptured :
    allUnder.bind inspect =
      some ⟨[0,0],x 0,.p 1 0,[⟨[],s,0⟩],[0,0,0],[.p 1 0],.variable ⟨s,0⟩ 3⟩ := by
  decide

def exLUnder : Option (Located exLeftRoot 2) := do
  let first ← prepare exLeftH
  followBody first 0

theorem exLRetainsGuardedBody :
    exLUnder.bind inspect =
      some ⟨[0],x 0,.p 1 0,[⟨[],s,0⟩],[0,0],[.p 1 0],.variable ⟨s,0⟩ 4⟩ := by
  decide

end HigherScope
end StockLazyLogicalExec
