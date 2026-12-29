import SourceProofTransport.Source.StockReadyAll
import GuardedSequentEditor.Occurrence.Envelope
import SourceProofTransport.Source.StockPreparedTheorySource
import SourceProofTransport.Source.StockDeferredReadyAll
import SourceProofTransport.Source.StockCompCanonicalDirect
import GuardedSequentEditor.SourceHead.Reveal

set_option warningAsError true
namespace StockLazyShellLocal

open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockTheoryLeafEnvelope (Root Cursor seek move moveWith nominal)
open StockIndexedCutTree
open StockArithmeticTerminal (bad badRoof badNegative badCons)













theorem cut_plug_exec {root : Root} {k : Nat} {C F : Frame} {a : E} {l r : Role}
    (wf : a.kind k [] = some .fm) (L : View root k (⟨l,neg a⟩::F))
    (R : View root k (⟨r,pos a⟩::F))
    (p : StockIndexedCutTree.Full.ITree k L.canonical)
    (q : StockIndexedCutTree.Full.ITree k R.canonical)
    (g : StockReadyAll.Env k C F) :
    StockReadyAll.step (.exec (.cut a l r wf (L.plug p) (R.plug q)) g) =
      .go (.exec (R.plug q) (.cons (.suspend (L.plug p) g) g)) := rfl

theorem and_plug_exec {root : Root} {k : Nat} {C F : Frame} {a b : E} {l r focus : Role}
    (focusAt : Read F focus (neg (.conj a b))) (L : View root k (⟨l,neg a⟩::F))
    (R : View root k (⟨r,neg b⟩::F))
    (p : StockIndexedCutTree.Full.ITree k L.canonical)
    (q : StockIndexedCutTree.Full.ITree k R.canonical)
    (g : StockReadyAll.Env k C F) :
    StockReadyAll.step (.exec (.andF a b l r focusAt (L.plug p) (R.plug q)) g) =
      .go (.play (.pair (.suspend (L.plug p) g) (.suspend (R.plug q) g))
        (g.read focusAt) (.nil (E.conj a b))) := rfl

theorem badAndSelection {C : Frame} {A B : E} {p : Role} (l r : Role)
    (badC : badRoof (bracket C) = true)
    (h : Read C p (neg (.conj A B))) :
    badRoof (bracket ((if bad B then ⟨r,neg B⟩ else ⟨l,neg A⟩)::C)) = true := by
  have pick : (bad A || bad B) = true := badNegative badC h.mem
  by_cases q : bad B = true
  · simpa [q, StockIndexedCutTree.ITree.bracket_cons] using badCons badC q
  · have qa : bad A = true := by
      rcases Bool.or_eq_true_iff.mp pick with ha|hb
      · exact ha
      · exact False.elim (q hb)
    simpa [q, StockIndexedCutTree.ITree.bracket_cons] using badCons badC qa
end StockLazyShellLocal
namespace StockLazyShellLocal
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root Cursor moveWith nominal)


















end StockLazyShellLocal
namespace StockLazyShellLocal
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root Binder nominal)





















end StockLazyShellLocal
namespace StockLazyShellLocal
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root Cursor nominal Sealed Request reserveAt)





/-- Source-side leaf booking, with the stronger local equation. No cursor
restoration by executing the prefix and no subordinate provider is required. -/
structure Leaf {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) where
  request : Request
  atNode : reserveAt R u.source.path u.source.cursor u.source.header = some request

def Leaf.seal {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    (s : Leaf u) : Sealed R u.source.path :=
  ⟨s.request,by
    unfold StockTheoryLeafEnvelope.reserve
    rw [u.source.original]
    change (infer u.source.cursor.ctx u.source.cursor.proof >>= reserveAt R u.source.path u.source.cursor) =
      some s.request
    rw [u.source.checked]
    exact s.atNode⟩

theorem Leaf.owned {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    (s : Leaf u) : StockTheorySourceView.At R u.source.path u.source.cursor u.source.header s.request :=
  StockTheorySourceView.reserveAtView s.atNode

theorem Leaf.exactRoof {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    (s : Leaf u) : bracket F = s.request.target := by
  have h := s.owned
  rw [h.roof,h.scope,h.context]
  exact u.frame

theorem Leaf.exactHeight {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    (s : Leaf u) : s.request.context.length = k := by rw [s.owned.context,u.height]

/-- This is the only leaf-reveal that actually materializes in the narrow
fragment. Preflight only creates the source request/Number premises. -/
def Leaf.serveNat {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    (s : Leaf u) (n : StockDeferredReadyAll.PendingNat s.seal F) :
    StockDeferredReadyAll.Installed s.seal F :=
  StockDeferredReadyAll.serveNat n

theorem Leaf.serveNat_exact {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    (s : Leaf u) (n : StockDeferredReadyAll.PendingNat s.seal F) :
    (s.serveNat n).code.erase = (s.serveNat n).reply.proof ∧
    (s.serveNat n).reply.proof.audit k (bracket F) = true := by
  refine ⟨(s.serveNat n).exactLiteral,?_⟩
  let p := (s.serveNat n).reply.proof
  change p.audit k (bracket F) = true
  have first := congrArg (fun j : Nat => p.audit j s.request.target = true) s.exactHeight
  have second := congrArg (fun C : Br => p.audit k C = true) s.exactRoof.symm
  exact Eq.mp second (Eq.mp first (s.serveNat n).checked)

/-- Two genuinely deferred source-head cases. The constructor only
records the identified rule. Ind exposes known ordered work holes; a Comp
blueprint is partial and is not called readiness on its own. -/
inductive Deferred {R : Root} {k : Nat} {F : Frame} {u : Handle R k F} (s : Leaf u) where
  | comp (t : SortTy) (a : Fm) : s.request.rule = .comp t a → Deferred s
  | ind (a : Fm) : s.request.rule = .ind a → Deferred s

theorem Leaf.indJobs {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    (s : Leaf u) (a : Fm) (h : s.request.rule = .ind a) :
    ∃ p, StockIndMatrixEnvelope.prepare s.request = some p ∧ p.holes.length = 2 ∧
      p.holes.all (fun h => h.work.valid s.request.context.length) = true :=
  StockPreparedTheorySource.indSomePrepared s.seal a h

def Leaf.compBlueprint {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    (s : Leaf u) (t : SortTy) (a : Fm) (_h : s.request.rule = .comp t a) :
    Option StockCompCanonicalDirect.Blueprint :=
  StockCompCanonicalDirect.prepare s.seal

end StockLazyShellLocal
namespace StockLazyShellLocal
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root Cursor nominal Request reserveAt)

def Leaf.prepare {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) : Option (Leaf u) :=
  match h : reserveAt R u.source.path u.source.cursor u.source.header with
  | none => none
  | some r => some ⟨r,h⟩

namespace Smoke

def a : Fm := .eq .nat (.num .zero) (.num .zero)
def p : Pf := .eqRefl .nat (.num .zero)
def C : Ctx := .empty 2
def ea : E := form names a
def andRoot : Root := ⟨C,.andR p p⟩
def andHeader : Seq := ⟨[],[.and a a]⟩
def andRole : Role := ⟨[],[2,0]⟩
def andH : Handle andRoot 2 [⟨andRole,neg (.conj ea ea)⟩] :=
  rootHandle andRoot andHeader rfl (by decide)
def cachedAnd : AndInput C p p andHeader := ⟨[],[],a,a,rfl,rfl,rfl⟩
def andShown : Shell andRoot 2 [⟨andRole,neg (.conj ea ea)⟩] :=
  revealAuthAnd (P:=[]) (D:=[]) andH p p rfl cachedAnd rfl rfl rfl rfl

def cutRoot : Root := ⟨C,.cut a (.wkR a p) (.wkL a p)⟩
def cutHeader : Seq := ⟨[],[a]⟩
def cutH : Handle cutRoot 2 [⟨andRole,neg ea⟩] :=
  rootHandle cutRoot cutHeader rfl (by decide)
def cachedCut : CutInput C a (.wkR a p) (.wkL a p) cutHeader := ⟨[],[a],rfl,rfl,rfl,rfl⟩
def cutShown : Shell cutRoot 2 [⟨andRole,neg ea⟩] :=
  revealAuthCut (G:=[]) (P:=[]) (D:=[⟨andRole,neg ea⟩])
    cutH a (.wkR a p) (.wkL a p) rfl cachedCut (by decide) rfl rfl rfl

def shellSites {R : Root} {k : Nat} {F : Frame} (s : Shell R k F) :
    Site × Site × Site × Site :=
  match s with
  | .cut _ _ _ _ L R | .andF _ _ _ _ _ L R =>
    (L.h.source.path,R.h.source.path,L.h.source.cursor.targetPath,R.h.source.cursor.targetPath)

example : shellSites andShown = ([0],[1],[0,0],[1,0]) := by decide
example : shellSites cutShown = ([0],[1],[0,0],[1,0]) := by decide

def thinSlots {C F : Frame} : ThinMap C F → List Nat
  | .nil => []
  | .cons r m => r.slot :: thinSlots m

def lensPair {R : Root} {k : Nat} {F : Frame} (s : Shell R k F) : List Nat × List Nat :=
  match s with
  | .cut _ _ _ _ L R | .andF _ _ _ _ _ L R => (thinSlots L.pull,thinSlots R.pull)

/-- Equal-print parent E and Cut's -E are not collapsed. AndF drops the
old parent conjunction from the child frame rather than mapping it to x. -/
example : lensPair cutShown = ([0,1],[0,1]) := by decide
example : lensPair andShown = ([0],[0]) := by decide

def bookingPaths {R : Root} {k : Nat} {F : Frame} (s : Shell R k F) :
    Option (Site × Site) :=
  match s with
  | .cut .. => none
  | .andF _ _ _ _ _ L R => do
    let l ← Leaf.prepare L.h
    let r ← Leaf.prepare R.h
    return (l.request.sourcePath,r.request.sourcePath)

/-- The exact source children can be reserved independently without
building either arithmetic proof. -/
example : bookingPaths andShown = some ([0],[1]) := by decide
end Smoke
end StockLazyShellLocal
namespace StockLazyShellLocal
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root nominal)





end StockLazyShellLocal
namespace StockLazyShellLocal
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root nominal)



structure ScopedView (R : Root) (k : Nat) (C : Frame) where
  originalFrame : Frame
  original : View R k originalFrame
  overlay : StockScopeReady.Ren k
  frame : StockScopeReady.mapFrame overlay originalFrame = C

def ScopedView.pull {R : Root} {k : Nat} {C : Frame} (v : ScopedView R k C) :
    ThinMap C (StockScopeReady.mapFrame v.overlay v.original.canonical) :=
  Eq.mp (congrArg (fun D => ThinMap D (StockScopeReady.mapFrame v.overlay v.original.canonical))
    v.frame) (StockScopeReady.thinMap v.overlay v.original.pull)

theorem mappedRead_same_slot {k : Nat} (rho : StockScopeReady.Ren k) {F : Frame} {r : Role} {m : Signed}
    (h : Read F r m) : (StockScopeReady.readMap rho h).slot = h.slot := rfl

theorem pull_map_completion {R : Root} {k : Nat} {F : Frame} (v : View R k F)
    (rho : StockScopeReady.Ren k) (x : StockIndexedCutTree.Full.ITree k v.canonical) :
    StockScopeReady.treeMap rho (v.plug x) =
      .thin (StockScopeReady.thinMap rho v.pull) (StockScopeReady.treeMap rho x) := rfl

/-- Exact v2 action on a pair of delayed branches and an actual neutral
negative receiver. Its branch bodies retain the original suspensions. -/
theorem neutral_and_play {R : Root} {k : Nat} {C F : Frame} {a b : E} {l r f : Role}
    (L : View R k (⟨l,neg a⟩::F)) (K : View R k (⟨r,neg b⟩::F))
    (p : StockIndexedCutTree.Full.ITree k L.canonical)
    (q : StockIndexedCutTree.Full.ITree k K.canonical)
    (h : Read C f (neg (.conj a b))) (g : StockReadyAll.Env k C F) :
    StockReadyAll.step (.play (.pair (.suspend (L.plug p) g) (.suspend (K.plug q) g))
        (.neutral h) (.nil (E.conj a b))) =
      .andF a b (StockReadyAll.newRole C f 0) (StockReadyAll.newRole C f 1) h
        (.play (.suspend (L.plug p) (g.lift ⟨StockReadyAll.newRole C f 0,neg a⟩))
          (.neutral ⟨0,rfl⟩) (.nil a))
        (.play (.suspend (K.plug q) (g.lift ⟨StockReadyAll.newRole C f 1,neg b⟩))
          (.neutral ⟨0,rfl⟩) (.nil b)) := rfl

namespace Smoke
def andActual : Shell andRoot 2 [⟨andRole,neg (.conj ea ea)⟩] :=
  reveal (.andR (u:=andH) p p rfl cachedAnd) (by decide)

def cutActual : Shell cutRoot 2 [⟨andRole,neg ea⟩] :=
  reveal (.cut (u:=cutH) a (.wkR a p) (.wkL a p) rfl cachedCut) (by decide)

example : shellSites andActual = ([0],[1],[0,0],[1,0]) :=
  by decide
example : shellSites cutActual = ([0],[1],[0,0],[1,0]) :=
  by decide
example : lensPair andActual = ([0],[0]) := by decide
example : lensPair cutActual = ([0,1],[0,1]) := by decide
example : bookingPaths andActual = some ([0],[1]) := by decide
end Smoke

#print axioms reveal
#print axioms badAndSelection
#print axioms Leaf.serveNat_exact
#print axioms Leaf.indJobs

end StockLazyShellLocal
namespace StockLazyShellLocal.Smoke
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Cursor Request)

def selectedChild {R : StockTheoryLeafEnvelope.Root} {k : Nat} {F : Frame} (s : Shell R k F) :
    Option (Σ D : Frame, Handle R k D) :=
  match s with
  | .cut .. => none
  | .andF _ _ _ _ _ L _ => some ⟨L.canonical,L.h⟩

def leftFrame : Frame := [⟨edgeRole [] [⟨andRole,neg (.conj ea ea)⟩] 0,neg ea⟩]
def leftCursor : Cursor := ⟨C,[0],[0,0],p,[]⟩
def leftHeld : Handle andRoot 2 leftFrame :=
  ⟨⟨[0],leftCursor,rfl,⟨[],[a]⟩,rfl⟩,rfl,rfl,by decide⟩

theorem actualLeft : selectedChild andActual = some ⟨leftFrame,leftHeld⟩ := rfl

def leftRequest : Request :=
  ⟨andRoot,[0],[0,0],[],C,.eqRefl .nat (.num .zero),⟨[],[a]⟩,
    [⟨0,.result,.right 0,neg ea⟩],[neg ea]⟩
def leftBooked : Leaf leftHeld := ⟨leftRequest,rfl⟩
theorem actualBooked : Leaf.prepare leftHeld = some leftBooked := rfl

def leftPending : StockDeferredReadyAll.PendingNat leftBooked.seal leftFrame :=
  ⟨rfl,.zero,rfl,by decide,by decide,by decide,
    by intro i used; simp [StockScopedNumber.uses] at used,
    ⟨0,rfl⟩⟩

/-- No normalization or sibling material is used to prove that the strict
selected original NatEq leaf yields this exact checked installed code. -/
theorem actualLeftServes :
    (leftBooked.serveNat leftPending).reply.proof.audit 2 (bracket leftFrame) = true :=
  (leftBooked.serveNat_exact leftPending).2

end StockLazyShellLocal.Smoke
