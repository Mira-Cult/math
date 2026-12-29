import SourceProofTransport.Lazy.StockLazyRun
import SourceProofTransport.Indexed.StockIndexedLazyView

set_option warningAsError true

namespace StockLazyQuantRun
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root Cursor moveWith)
open StockLazyShellLocal
open StockLazyRun (Env Realization)
open StockScopeReady (Binding Ren mapFrame mapSign transport treeMap)

abbrev TreeK := StockIndexedCutTree.Full.ITree

/-- Fixed authored body shell following a guard-opening. The only leaves
are latent source Views; every intermediate focus is an exact ordered Read. -/
inductive Recipe (R : Root) (k : Nat) : Frame → Type where
  | view {F : Frame} : View R k F → Recipe R k F
  | notF {F : Frame} {r : Role} (a : E) (x : Role) :
      Read F r (neg (.neg a)) → Recipe R k (⟨x,pos a⟩::F) → Recipe R k F
  | andT {F : Frame} {r : Role} (a b : E) (x y : Role) :
      Read F r (pos (.conj a b)) → Recipe R k (⟨x,pos a⟩::⟨y,pos b⟩::F) → Recipe R k F
  | notT {F : Frame} {r : Role} (a : E) (x : Role) :
      Read F r (pos (.neg a)) → Recipe R k (⟨x,neg a⟩::F) → Recipe R k F

def Recipe.path {R : Root} {k : Nat} {F : Frame} : Recipe R k F → Site
  | .view v => v.h.source.path
  | .notF _ _ _ t | .andT _ _ _ _ _ t | .notT _ _ _ t => t.path

def Recipe.eager {R : Root} {k : Nat} {F : Frame} (o : Realization R k) :
    Recipe R k F → TreeK k F
  | .view v => v.plug (o v.h)
  | .notF a x h t => .notF a x h (t.eager o)
  | .andT a b x y h t => .andT a b x y h (t.eager o)
  | .notT a x h t => .notT a x h (t.eager o)

/-- The source body is still unapplied. Fresh allocates a new current
nominal, and specialization uses an already selected typed actual term. -/
structure Family (R : Root) (k s n : Nat) (a : E) (F : Frame) (r : Role) where
  roof : bound (bracket F) ≤ n
  matrix : a.roof ≤ n
  code : Recipe R k (⟨r,neg (E.plug (.p s n) 0 a)⟩::F)

theorem familyRepaint {k s n : Nat} {F : Frame} {a : E} {r : Role}
    (b : Binding k) (bs : b.sort = s) (bn : b.key = n)
    (hf : bound (bracket F) ≤ n) (ha : a.roof ≤ n) :
    mapFrame [b] (⟨r,neg (E.plug (.p s n) 0 a)⟩::F) = ⟨r,neg (E.plug b.term 0 a)⟩::F := by
  have roof : bound (bracket F) ≤ b.key := bn ▸ hf
  have bore : a.roof ≤ b.key := bn ▸ ha
  have fEq := (StockScopeReady.map_unchanged b [] F roof).trans (StockScopeReady.frame_empty F)
  have formEq := (StockScopeReady.paintBorn [] b a bore).trans
    (by rw [StockScopeReady.paint_empty])
  change (⟨r,neg (paint (StockScopeReady.lookup [b]) (E.plug (.p s n) 0 a))⟩::mapFrame [b] F) = _
  rw [← bs,← bn,formEq,fEq]

/-- Exact source recipe, unopened overlay and actual retained lazy Env.
The overlay is interpreted only as requested; no Tree is stored here. -/
structure ScopedExec (R : Root) (k : Nat) (C : Frame) where
  original : Frame
  current : Frame
  code : Recipe R k original
  overlay : Ren k
  frame : mapFrame overlay original = current
  env : Env R k C current

def ScopedExec.eager {R : Root} {k : Nat} {C : Frame} (o : Realization R k)
    (d : ScopedExec R k C) : StockReadyAll.Cmd k C :=
  .exec (transport d.frame (treeMap d.overlay (d.code.eager o))) (d.env.eager o)

structure FreshAction (R : Root) (k : Nat) (C : Frame) where
  sort : Nat
  body : E
  nominal : Nat
  role : Role
  focusRole : Role
  focus : Read C focusRole (neg (.all sort body))
  bound : RichGentzen.bound (bracket C) ≤ nominal
  child : ScopedExec R k (⟨role,neg (E.plug (.p sort nominal) 0 body)⟩::C)

def FreshAction.eager {R : Root} {k : Nat} {C : Frame} (o : Realization R k)
    (a : FreshAction R k C) : StockReadyAll.Action k C :=
  .fresh a.sort a.body a.nominal a.role a.focus a.bound (a.child.eager o)

def fresh {R : Root} {k s n : Nat} {C F : Frame} {a : E} {r f : Role}
    (p : Family R k s n a F r) (g : Env R k C F) (h : Read C f (neg (.all s a))) :
    FreshAction R k C :=
  let m := bound (bracket C)
  let x := StockReadyAll.newRole C f 0
  let step := Binding.nominal k s n m
  let row : Row := ⟨x,neg (E.plug (.p s m) 0 a)⟩
  ⟨s,a,m,x,f,h,Nat.le_refl _,
    ⟨_,_,p.code,[step],familyRepaint step rfl rfl p.roof p.matrix,
      .cons (.negative (.plain ⟨0,rfl⟩)) (g.lift row)⟩⟩

def specialize {R : Root} {k s n : Nat} {C F : Frame} {a t : E} {r : Role}
    (p : Family R k s n a F r) (g : Env R k C F)
    (ht : t.kind k [] = some (.obj s)) (value : StockLazyRun.Negative C (E.plug t 0 a)) :
    ScopedExec R k C :=
  let step := Binding.actual n t ht
  ⟨_,_,p.code,[step],familyRepaint step rfl rfl p.roof p.matrix,.cons (.negative value) g⟩

private theorem oldFresh {k s n : Nat} {C F : Frame} {a : E} {r f : Role}
    (p : TreeK k (⟨r,neg (E.plug (.p s n) 0 a)⟩::F))
    (roof : bound (bracket F) ≤ n) (body : a.roof ≤ n)
    (g : StockReadyAll.Env k C F) (h : Read C f (neg (.all s a))) :
    let m := bound (bracket C)
    let x := StockReadyAll.newRole C f 0
    let row : Row := ⟨x,neg (E.plug (.p s m) 0 a)⟩
    StockReadyAll.step (.play (.family roof body p g) (.neutral h) (.nil (E.all s a))) =
      .fresh s a m x h (Nat.le_refl _) (.exec (StockScopeReady.rebase p roof body m)
        (.cons (.neutral ⟨0,rfl⟩) (g.lift row))) := rfl

theorem fresh_eager {R : Root} {k s n : Nat} {C F : Frame} {a : E} {r f : Role}
    (o : Realization R k) (p : Family R k s n a F r) (g : Env R k C F)
    (h : Read C f (neg (.all s a))) :
    (fresh p g h).eager o =
      StockReadyAll.step (.play (.family p.roof p.matrix (p.code.eager o) (g.eager o))
        (.neutral h) (.nil (E.all s a))) := by
  rw [oldFresh]
  let m := bound (bracket C)
  let row : Row := ⟨StockReadyAll.newRole C f 0,neg (E.plug (.p s m) 0 a)⟩
  change StockReadyAll.Action.fresh s a m (StockReadyAll.newRole C f 0) h (Nat.le_refl _)
      (.exec _ (.cons (.neutral ⟨0,rfl⟩) ((g.lift row).eager o))) =
    StockReadyAll.Action.fresh s a m (StockReadyAll.newRole C f 0) h (Nat.le_refl _)
      (.exec _ (.cons (.neutral ⟨0,rfl⟩) ((g.eager o).lift row)))
  rw [StockLazyRun.Env.eager_lift]
  rfl

theorem specialize_eager {R : Root} {k s n : Nat} {C F : Frame} {a t : E} {r : Role}
    (o : Realization R k) (p : Family R k s n a F r) (g : Env R k C F)
    (ht : t.kind k [] = some (.obj s)) (v : StockLazyRun.Negative C (E.plug t 0 a)) :
    (specialize p g ht v).eager o =
      StockReadyAll.Cmd.exec (StockScopeReady.specialize (p.code.eager o) p.roof p.matrix ht)
        (.cons v.eager (g.eager o)) := rfl

theorem fresh_source {R : Root} {k s n : Nat} {C F : Frame} {a : E} {r f : Role}
    (p : Family R k s n a F r) (g : Env R k C F) (h : Read C f (neg (.all s a))) :
    (fresh p g h).child.code.path = p.code.path ∧ (fresh p g h).focus.slot = h.slot :=
  ⟨rfl,rfl⟩

#print axioms fresh_eager
#print axioms specialize_eager
end StockLazyQuantRun
namespace StockLazyQuantRun
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root Cursor moveWith)
open StockLazyShellLocal
open StockLazyRun (Env Realization)

private theorem oldInstance {k s n : Nat} {C F : Frame} {a t : E} {r : Role}
    (p : TreeK k (⟨r,neg (E.plug (.p s n) 0 a)⟩::F))
    (roof : bound (bracket F) ≤ n) (body : a.roof ≤ n)
    (g : StockReadyAll.Env k C F) (ht : t.kind k [] = some (.obj s))
    (q : StockReadyAll.Value k C (neg (E.plug t 0 a))) :
    StockReadyAll.step (.play (.family roof body p g) (.request t ht q) (.nil (E.all s a))) =
      .go (.exec (StockScopeReady.specialize p roof body ht) (.cons q g)) := rfl

theorem selectInstance_eager {R : Root} {k s n : Nat} {C F : Frame} {a t : E} {r : Role}
    (o : Realization R k) (p : Family R k s n a F r) (g : Env R k C F)
    (ht : t.kind k [] = some (.obj s)) (v : StockLazyRun.Negative C (E.plug t 0 a)) :
    .go ((specialize p g ht v).eager o) =
      StockReadyAll.step (.play (.family p.roof p.matrix (p.code.eager o) (g.eager o))
        (.request t ht v.eager) (.nil (E.all s a))) := by
  rw [oldInstance,specialize_eager]

/-- Extract the same latent View only at the final shell surface, preserving
the actual overlay and pulling the held environment along its full lens. -/
structure ScopedDemand (R : Root) (k : Nat) (C : Frame) where
  frame : Frame
  view : ScopedView R k frame
  held : Env R k C (StockScopeReady.mapFrame view.overlay view.original.canonical)

def enterScoped {R : Root} {k : Nat} {C F D : Frame}
    (v : View R k F) (rho : StockScopeReady.Ren k)
    (eq : StockScopeReady.mapFrame rho F = D) (g : Env R k C D) :
    ScopedDemand R k C :=
  let pane : ScopedView R k D := ⟨F,v,rho,eq⟩
  ⟨D,pane,g.pull pane.pull⟩

theorem scopedPull_eager {R : Root} {k : Nat} {C F D : Frame}
    (v : View R k F) (rho : StockScopeReady.Ren k) (eq : StockScopeReady.mapFrame rho F = D)
    (g : Env R k C D) (o : Realization R k) :
    let entered := enterScoped v rho eq g
    let material := StockIndexedCutTree.Full.Graft.LazyView.install entered.view (o v.h)
    StockReadyAll.step (.exec material (g.eager o)) =
      .go (.exec (StockScopeReady.treeMap rho (o v.h)) (entered.held.eager o)) := by
  dsimp only [enterScoped]
  change StockReadyAll.Action.go
      (.exec (StockScopeReady.treeMap rho (o v.h))
        ((g.eager o).pull (ScopedView.pull ⟨F,v,rho,eq⟩))) =
    StockReadyAll.Action.go
      (.exec (StockScopeReady.treeMap rho (o v.h))
        ((g.pull (ScopedView.pull ⟨F,v,rho,eq⟩)).eager o))
  rw [StockLazyRun.Env.eager_pull]

namespace Smoke

/-- The exact original AllR source, not an externally supplied raw template. -/
def ctx : Ctx := .empty 2
def phi : Fm := .eq .nat (.num (.var 0)) (.num (.var 0))
def childPf : Pf := .eqRefl .nat (.num (.var 0))
def rootPf : Pf := .allR .nat phi ⟨[],[]⟩ childPf
def launch : Root := ⟨ctx,rootPf⟩
def rootQ : Z3Source.Seq := ⟨[],[.all .nat phi]⟩

def matrix : E := form (enter names .nat) phi
def outer : E := StockNominalShells.allBody .nat matrix
def q : Role := ⟨[],[2,0]⟩
def F : Frame := [⟨q,neg (.all 0 outer)⟩]
def rootHeld : Handle launch 2 F := rootHandle launch rootQ rfl (by decide)
def old : Nat := bound (bracket F)

def opened : E := .p 0 old
def guard0 : E := StockNominalShells.G .nat opened
def body0 : E := E.plug opened 0 matrix
def localRole : Role := ⟨[0],[0]⟩
def markAnd : Role := ⟨[0],[1]⟩
def markGuard : Role := ⟨[0],[2]⟩
def markNegative : Role := ⟨[0],[3]⟩
def markBody : Role := ⟨[0],[4]⟩

def F0 : Frame := ⟨localRole,neg (E.plug opened 0 outer)⟩::F
def F1 : Frame := ⟨markAnd,pos (.conj guard0 (.neg body0))⟩::F0
def F2 : Frame := ⟨markGuard,pos guard0⟩::⟨markNegative,pos (.neg body0)⟩::F1
def F3 : Frame := ⟨markBody,neg body0⟩::F2
def leafFrame : Frame := [⟨markGuard,pos guard0⟩,⟨markBody,neg body0⟩]

def originalKid : Cursor :=
  ⟨ctx.push .nat,[0],[0,0,0,0,0],childPf,[⟨[],.nat,old⟩]⟩
def leaf : Handle launch 2 leafFrame :=
  rootHeld.child 0 originalKid rfl ⟨[],[phi]⟩ rfl rfl rfl (by decide)

def bodyView : View launch 2 F3 :=
  ⟨leafFrame,leaf,.cons ⟨1,rfl⟩ (.cons ⟨0,rfl⟩ .nil)⟩

def bodyCode : Recipe launch 2 F0 :=
  .notF (.conj guard0 (.neg body0)) markAnd ⟨0,rfl⟩
    (.andT guard0 (.neg body0) markGuard markNegative ⟨0,rfl⟩
      (.notT body0 markBody ⟨1,rfl⟩ (.view bodyView)))

def sourceFamily : Family launch 2 0 old outer F localRole :=
  ⟨Nat.le_refl _,by decide,bodyCode⟩

def high : Row := ⟨⟨[],[9]⟩,pos (.eq (.p 0 99) (.p 0 99))⟩

def actualFresh : FreshAction launch 2 (high::F) :=
  fresh sourceFamily ((Env.seed F).lift high) ⟨1,rfl⟩

theorem opensHigh : actualFresh.nominal = 100 ∧ actualFresh.focus.slot = 1 ∧
    actualFresh.child.code.path = [0] ∧ leaf.source.cursor.targetPath = [0,0,0,0,0] ∧ old = 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def atZero : Row := ⟨⟨[1],[9]⟩,neg (E.plug .zero 0 outer)⟩
def actualZero : ScopedExec launch 2 (atZero::F) :=
  specialize (t:=.zero) sourceFamily ((Env.seed F).lift atZero) rfl (.plain ⟨0,rfl⟩)

theorem opensAtActualZero :
    actualZero.current = ⟨localRole,neg (E.plug .zero 0 outer)⟩::F ∧
    actualZero.overlay.head?.map (·.term) = some .zero ∧ actualZero.code.path = [0] :=
  ⟨rfl,rfl,rfl⟩

def exactOldMaterialRequest : Option (Leaf leaf) := Leaf.prepare leaf

theorem selectedSourcePort : exactOldMaterialRequest.map (fun x => x.request.sourcePath) = some [0] :=
  rfl

end Smoke
end StockLazyQuantRun
namespace StockLazyQuantRun

open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal

/-- Pure metadata walk only. It returns the original typed body source
without materializing the body or overwriting its nominal binder stack. -/
def Recipe.source {R : Root} {k : Nat} {F : Frame} :
    Recipe R k F → (D : Frame) × Handle R k D
  | .view v => ⟨v.canonical,v.h⟩
  | .notF _ _ _ next | .andT _ _ _ _ _ next | .notT _ _ _ next => next.source

namespace Smoke

theorem freshRetainsExactSource :
    actualFresh.child.code.source = ⟨leafFrame,leaf⟩ ∧
    actualFresh.child.overlay.head?.map (fun b => (b.sort,b.key,b.term)) =
      some (0,old,E.p 0 (actualFresh.nominal)) :=
  ⟨rfl,rfl⟩

def samePrintShadow : Row := ⟨⟨[],[7]⟩,neg (.all 0 outer)⟩

/-- A formula-equal occurrence at the first physical slot does not
establish the input Play/receiver role of the original right focus. -/
theorem freshWrongReceiver :
    (readAt (samePrintShadow::high::F) q (neg (.all 0 outer)) 0).isSome = false ∧
    (readAt (samePrintShadow::high::F) q (neg (.all 0 outer)) 2).isSome = true :=
  ⟨rfl,rfl⟩

end Smoke
end StockLazyQuantRun
