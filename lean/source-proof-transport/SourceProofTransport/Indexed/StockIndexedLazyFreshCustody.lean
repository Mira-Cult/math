import SourceProofTransport.Lazy.StockLazyQuantRun
import SourceProofTransport.Indexed.StockIndexedLazyCustody
import SourceProofTransport.Lazy.StockLazyStructuralRun
import SourceProofTransport.Indexed.StockIndexedLazyProviderGate
import SourceProofTransport.Indexed.StockIndexedLazyExchange
set_option autoImplicit false

/-! Actual Fresh from Class, with descriptor, scope and ordered capture
kept separate. Finite spine proof is only for genuinely revealed
structural commands; no claim of a full dispatcher for scoped recipes. -/
namespace StockIndexedCutTree.Full.Graft.LazyFreshCustody

open RichGentzen RichGentzen.Signed
open StockIndexedCutTree (Role Row Frame Read ThinMap bracket)
open StockIndexedCutTree.AndGate (parentIndex readParent readParent_index read_ext)
open StockLazyShellLocal
open StockTheoryLeafEnvelope (Root)
open StockLazyRun (Env Value Cmd Action)
open StockLazyQuantRun (Family Recipe fresh specialize ScopedExec enterScoped)
open StockReadyMath (liftRead)
open StockScopeReady (Ren mapFrame readMap)
open LazyCustody (readPull readLift)

theorem fresh_retains_source {R : Root} {k s n : Nat} {C F : Frame} {a : E} {r f : Role}
    (p : Family R k s n a F r) (g : Env R k C F) (focus : Read C f (neg (.all s a))) :
    (fresh p g focus).child.code.source = p.code.source ∧
    (fresh p g focus).focusRole = f ∧
    (fresh p g focus).focus = focus := ⟨rfl,rfl,rfl⟩

theorem fresh_new_value {R : Root} {k s n : Nat} {C F : Frame} {a : E} {r f : Role}
    (p : Family R k s n a F r) (g : Env R k C F) (focus : Read C f (neg (.all s a))) :
    let action := fresh p g focus
    let source : Row := ⟨r,neg (E.plug (.p s action.nominal) 0 a)⟩
    action.child.env.read (Deferred.newest source) = .negative (.plain ⟨0,rfl⟩) := rfl

theorem fresh_old_value {R : Root} {k s n : Nat} {C F : Frame} {a : E} {r f old : Role}
    {m : Signed} (p : Family R k s n a F r) (g : Env R k C F)
    (focus : Read C f (neg (.all s a))) (captured : Read F old m) :
    let action := fresh p g focus
    let formula := neg (E.plug (.p s action.nominal) 0 a)
    action.child.env.read (liftRead captured ⟨r,formula⟩) =
      (g.read captured).lift ⟨action.role,formula⟩ := by
  change ((g.lift ⟨_,neg (E.plug (.p s (bound (bracket C))) 0 a)⟩).read captured) = _
  exact readLift g _ captured

theorem specialize_reads {R : Root} {k s n : Nat} {C F : Frame} {a t : E} {r old : Role}
    {m : Signed} (p : Family R k s n a F r) (g : Env R k C F)
    (selected : t.kind k [] = some (.obj s))
    (v : StockLazyRun.Negative C (E.plug t 0 a)) (captured : Read F old m) :
    let child := specialize p g selected v
    let node : Row := ⟨r,neg (E.plug t 0 a)⟩
    child.env.read (Deferred.newest node) = .negative v ∧
    child.env.read (liftRead captured node) = g.read captured ∧
    child.code.source = p.code.source := ⟨rfl,rfl,rfl⟩

theorem scoped_held_value {R : Root} {k : Nat} {C F D : Frame}
    (v : View R k F) (rho : Ren k) (eq : mapFrame rho F = D) (g : Env R k C D)
    {r : Role} {s : Signed} (d : Read v.canonical r s) :
    let request := enterScoped v rho eq g
    let current := Scope.readReframe eq (readMap rho (readParent v.pull d))
    request.held.read (readMap rho d) = g.read current := by
  dsimp only [enterScoped]
  rw [readPull]
  congr 1
  exact LazyView.scopedParent ⟨F,v,rho,eq⟩ d

/-- Inputs are genuine Class reveal equations, not reconstructed from
the ordered frame after erasure. -/
structure StructuralEdge {R : Root} {k : Nat} {F : Frame} (hk : 1 < k)
    (h : Handle R k F) (v : View R k F) : Prop where
  actual : ∀ {C : Frame} (g : Env R k C F),
    StockLazyStructuralRun.next hk (.source h g) = .reveal (.pull v g)
  source : v.h.source.path = h.source.path ++ [0]
  target : v.h.source.cursor.targetPath = h.source.cursor.targetPath ++ [0]
  scope : v.h.source.cursor.binders = h.source.cursor.binders


theorem structuralUnfocus {R : Root} {k : Nat} {F : Frame} (h : Handle R k F)
    (side : StockLazyStructuralRun.Side) (i : Nat) (p : Z3Source.Pf) (hk : 1 < k)
    (tag : h.source.cursor.proof = side.orig i p) :
    StructuralEdge hk h (StockLazyStructuralRun.unfocusView h side i p tag) := by
  let proof := LazyExchange.unfoldLaw h side i p tag
  exact ⟨fun g => LazyExchange.actualUnfocusNext h g hk side i p tag,
    proof.originalChild,proof.targetChild,proof.capture⟩

/-- Once the exact compiler-provided Wk/Ctr layout has been proved, the
transport uses the same actual dispatcher. This is an introduction rule
for the chain, not a claim every opaque head has such a layout. -/
theorem structuralShift {R : Root} {k : Nat} {F : Frame} (hk : 1 < k)
    {h : Handle R k F} {v : View R k F} {mode : LazyStructural.Shift} {P : Br}
    (chosen : ∀ {C : Frame} (g : Env R k C F),
      StockLazyStructuralRun.next hk (.source h g) = .reveal (.pull v g))
    (law : LazyStructural.ShiftLaw h mode P v) : StructuralEdge hk h v :=
  ⟨chosen,law.childPath,law.stencil,law.scopeKept⟩

inductive Chain {R : Root} {k : Nat} (hk : 1 < k) :
    {F D : Frame} → Handle R k F → Handle R k D → Type where
  | stay {F : Frame} (h : Handle R k F) : Chain hk h h
  | link {F D : Frame} {h : Handle R k F} {last : Handle R k D}
      (v : View R k F) (origin : StructuralEdge hk h v) :
      Chain hk v.h last → Chain hk h last

def Chain.steps {R : Root} {k : Nat} {hk : 1 < k} {F D : Frame}
    {h : Handle R k F} {last : Handle R k D} (p : Chain hk h last) : Nat :=
  match p with
  | .stay _ => 0
  | .link _ _ next => next.steps+1

def Chain.map {R : Root} {k : Nat} {hk : 1 < k} {F D : Frame}
    {h : Handle R k F} {last : Handle R k D} (p : Chain hk h last) : ThinMap F D :=
  match p with
  | .stay h => Thin.identity _
  | .link v _ next => Thin.thenDo v.pull next.map

def Chain.shift {R : Root} {k : Nat} {hk : 1 < k} {C F D : Frame}
    {h : Handle R k F} {last : Handle R k D} (p : Chain hk h last)
    (g : Env R k C F) : Env R k C D :=
  match p with
  | .stay _ => g
  | .link v _ next => next.shift (g.pull v.pull)

theorem identityParent {F : Frame} {r : Role} {s : Signed} (d : Read F r s) :
    readParent (Thin.identity F) d = d := by
  apply read_ext
  have e := readParent_index (Thin.identity F) d
  change parentIndex (Thin.select F id _) d.slot = _ at e
  rw [LazyView.select_index,ite_eq_left (Deferred.readInBounds d)] at e
  exact (Option.some.inj e).symm

theorem Chain.read_shift {R : Root} {k : Nat} {hk : 1 < k} {C F D : Frame}
    {h : Handle R k F} {last : Handle R k D} (p : Chain hk h last)
    (g : Env R k C F) {r : Role} {s : Signed} (d : Read D r s) :
    (p.shift g).read d = g.read (readParent p.map d) := by
  induction p with
  | stay =>
    change g.read d = g.read (readParent (Thin.identity _) d)
    rw [identityParent]
  | link v edge tail ih =>
    change (tail.shift (g.pull v.pull)).read d = g.read (readParent (Thin.thenDo v.pull tail.map) d)
    rw [ih,readPull,LazyView.thenDo_exact]

theorem Chain.lineage {R : Root} {k : Nat} {hk : 1 < k} {F D : Frame}
    {h : Handle R k F} {last : Handle R k D} (p : Chain hk h last) :
    last.source.path = h.source.path ++ List.replicate p.steps 0 ∧
    last.source.cursor.targetPath = h.source.cursor.targetPath ++ List.replicate p.steps 0 ∧
    last.source.cursor.binders = h.source.cursor.binders := by
  induction p with
  | stay => simp [Chain.steps]
  | link v edge tail ih =>
    rcases ih with ⟨src,tgt,binders⟩
    refine ⟨?_,?_,binders.trans edge.scope⟩
    · rw [src,edge.source,Chain.steps,List.replicate_succ,List.append_assoc]
      rfl
    · rw [tgt,edge.target,Chain.steps,List.replicate_succ,List.append_assoc]
      rfl

def Chain.view {R : Root} {k : Nat} {hk : 1 < k} {F D : Frame}
    {h : Handle R k F} {last : Handle R k D} (p : Chain hk h last) : View R k F :=
  ⟨D,last,p.map⟩

def Chain.enterScoped {R : Root} {k : Nat} {hk : 1 < k} {C F D Current : Frame}
    {h : Handle R k F} {last : Handle R k D} (p : Chain hk h last) (rho : Ren k)
    (frame : mapFrame rho F = Current) (g : Env R k C Current) :=
  StockLazyQuantRun.enterScoped p.view rho frame g

theorem Chain.scopedLookup {R : Root} {k : Nat} {hk : 1 < k} {C F D Current : Frame}
    {h : Handle R k F} {last : Handle R k D} (p : Chain hk h last) (rho : Ren k)
    (frame : mapFrame rho F = Current) (g : Env R k C Current) {r : Role} {s : Signed}
    (d : Read D r s) :
    let reached := p.enterScoped rho frame g
    let original := readParent p.map d
    reached.view.original.h = last ∧
    reached.held.read (readMap rho d) = g.read (Scope.readReframe frame (readMap rho original)) :=
  ⟨rfl,scoped_held_value p.view rho frame g d⟩


/-- Execute the actual scoped pull helper at every authenticated
structural view, not once on a forgiving formula-only flattened lens. -/
def Chain.walkScoped {R : Root} {k : Nat} {hk : 1 < k} {C F D : Frame}
    {h : Handle R k F} {last : Handle R k D} (p : Chain hk h last) (rho : Ren k)
    (g : Env R k C (mapFrame rho F)) : Env R k C (mapFrame rho D) :=
  match p with
  | .stay _ => g
  | .link v _ tail => tail.walkScoped rho (StockLazyQuantRun.enterScoped v rho rfl g).held

theorem Chain.walkScoped_read {R : Root} {k : Nat} {hk : 1 < k} {C F D : Frame}
    {h : Handle R k F} {last : Handle R k D} (p : Chain hk h last) (rho : Ren k)
    (g : Env R k C (mapFrame rho F)) {r : Role} {s : Signed} (d : Read D r s) :
    (p.walkScoped rho g).read (readMap rho d) =
      g.read (readMap rho (readParent p.map d)) := by
  induction p with
  | stay =>
    change g.read (readMap rho d) = g.read (readMap rho (readParent (Thin.identity _) d))
    rw [identityParent]
  | link v edge tail ih =>
    change (tail.walkScoped rho (StockLazyQuantRun.enterScoped v rho rfl g).held).read (readMap rho d) =
      g.read (readMap rho (readParent (Thin.thenDo v.pull tail.map) d))
    calc
      _ = (StockLazyQuantRun.enterScoped v rho rfl g).held.read
          (readMap rho (readParent tail.map d)) := ih _ _
      _ = g.read (readMap rho (readParent v.pull (readParent tail.map d))) :=
        scoped_held_value v rho rfl g _
      _ = _ := by rw [LazyView.thenDo_exact]

theorem genuineFreshThenDirectView {R : Root} {k s n : Nat} {C F D : Frame}
    {a : E} {r f : Role} {hk : 1 < k}
    (p : Family R k s n a F r) (g : Env R k C F) (focus : Read C f (neg (.all s a)))
    (v : View R k (⟨r,neg (E.plug (.p s n) 0 a)⟩::F)) (exactBody : p.code = .view v)
    {last : Handle R k D} (rest : Chain hk v.h last) {owner : Role} {m : Signed}
    (d : Read D owner m) :
    let opened := fresh p g focus
    let selected := StockLazyQuantRun.enterScoped v opened.child.overlay opened.child.frame opened.child.env
    let next := rest.walkScoped opened.child.overlay selected.held
    let old := readParent v.pull (readParent rest.map d)
    opened.child.code.source = ⟨v.canonical,v.h⟩ ∧
    last.source.path = v.h.source.path ++ List.replicate rest.steps 0 ∧
    next.read (readMap opened.child.overlay d) =
      opened.child.env.read (Scope.readReframe opened.child.frame (readMap opened.child.overlay old)) := by
  dsimp only
  refine ⟨?_,rest.lineage.1,?_⟩
  · change p.code.source = _
    rw [exactBody]
    rfl
  · exact (rest.walkScoped_read _ _ d).trans
      (scoped_held_value v _ (fresh p g focus).child.frame _ _)

inductive Proper {R : Root} {k : Nat} {C : Frame} (hk : 1 < k) :
    Cmd R k C → Nat → Cmd R k C → Prop where
  | nil (j : Cmd R k C) : Proper hk j 0 j
  | reveal {j q endAt : Cmd R k C} {n : Nat} :
      StockLazyStructuralRun.next hk j = .reveal q → Proper hk q n endAt →
      Proper hk j (n+1) endAt
  | go {j q endAt : Cmd R k C} {n : Nat} :
      StockLazyStructuralRun.next hk j = .go q → Proper hk q n endAt →
      Proper hk j (n+1) endAt

theorem Chain.actual {R : Root} {k : Nat} {hk : 1 < k} {C F D : Frame}
    {h : Handle R k F} {last : Handle R k D} (p : Chain hk h last)
    (g : Env R k C F) :
    Proper hk (.source h g) (2*p.steps) (.source last (p.shift g)) := by
  induction p with
  | stay => exact .nil _
  | link v edge tail ih =>
    rw [Chain.steps,show 2*(tail.steps+1) = (2*tail.steps+1)+1 by omega]
    exact .reveal (edge.actual _) (.go rfl (ih (g.pull v.pull)))


/-- A status query for provider registration still inspects the original
sealed request, even after Fresh changed the active names. -/
def recipePreflight {R : Root} {k : Nat} {F : Frame}
    (body : Recipe R k F) (lease : LazyProviderGate.Lease) (offer : LazyProviderGate.Offer) : Bool :=
  (LazyProviderGate.preflight body.source.2 lease offer).isSome

theorem fresh_preflight {R : Root} {k s n : Nat} {C F : Frame} {a : E} {r f : Role}
    (p : Family R k s n a F r) (g : Env R k C F) (focus : Read C f (neg (.all s a)))
    (lease : LazyProviderGate.Lease) (offer : LazyProviderGate.Offer) :
    recipePreflight (fresh p g focus).child.code lease offer = recipePreflight p.code lease offer := rfl

#print axioms fresh_preflight
#print axioms fresh_retains_source
#print axioms fresh_new_value
#print axioms fresh_old_value
#print axioms Chain.actual
#print axioms Chain.scopedLookup
#print axioms Chain.walkScoped_read
#print axioms genuineFreshThenDirectView
end StockIndexedCutTree.Full.Graft.LazyFreshCustody

