import OrdinalAnalysisAdaptersOrbitPositionsTyped436.PureTreeConversion
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.NumericTerms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
universe u v
namespace NativeLongAsk.IterativeCollapseTerms.Abstract
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping
open NativeLongAsk.ParametricPR.Typed (cn)
open NativeQuery.NativeSelectedSemantics (NumRep)
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) {g : Nat}

abbrev ClosedTm (g : Nat) (a : Ty) := Tm g [] [] a

/-- A roster of lexical package occurrences. All packages use the
concrete hidden types PL,L. The only assumptions are bookkeeping: the
strictly smaller selected child and its containment at the requested tag.
No conversion, representation, transport or collapse theorem is assumed. -/
structure Occurrences (I : Type u) (lt : I→I→Prop) (g : Nat) where
  Occ : Type v
  tag : Occ→I
  label : I→Nat
  package : Occ → ClosedTm g (M PL L)
  child : (o : Occ) → (b : I) → lt b (tag o) → Occ
  childLess : ∀ o b (h : lt b (tag o)),lt (tag (child o b h)) (tag o)
  childContains : ∀ o b (h : lt b (tag o)),tag (child o b h)=b ∨ lt b (tag (child o b h))

variable (sys : Occurrences I lt g)

def Occurrences.contains (o : sys.Occ) (b : I) : Prop := sys.tag o=b ∨ lt b (sys.tag o)

/-- A local/global representation triple at a fixed semantic class.
Its tree predicate is defined before the root recursion of local vectors. -/
structure RepSuite (b : I) where
  tree : ClosedTm g L → ClassTree wf b → Prop
  localRep : sys.Occ → ClosedTm g PL → ClassTree wf b → Prop
  global : ClosedTm g W → ClassTree wf b → Prop

/-- Raw-tree recursion. A callback at a high node is tested against
all global representations of every abstract smaller-class input. -/
noncomputable def rawRep (b : I) (below : ∀ c,lt c b→RepSuite wf sys c) :
    RawTree {c : I // lt c b} (fun c => ClassTree wf c.val) → ClosedTm g L → Prop :=
  RawTree.rec (motive:=fun _ => ClosedTm g L → Prop)
    (fun x => PureConv x.term (lZero (g:=g) (Δ:=[]) (Γ:=[])).term)
    (fun _ rep x => ∃ y : ClosedTm g L, PureConv x.term (lSucc y).term ∧ rep y)
    (fun _ rep x => ∃ f : ClosedTm g (.arr CN L), PureConv x.term (lNum f).term ∧ ∀ n (k : ClosedTm g CN),NumRep n k.term → rep n (f.app k))
    (fun c _ rep x => ∃ k : ClosedTm g CN, ∃ f : ClosedTm g (.arr W L), NumRep (sys.label c.val) k.term ∧ PureConv x.term (lHigh k f).term ∧
      ∀ t w,(below c.val c.property).global w t → rep t (f.app w))

def treeRep (b : I) (below : ∀ c,lt c b→RepSuite wf sys c) (x : ClosedTm g L) (t : ClassTree wf b) : Prop :=
  rawRep wf sys b below (t.unroll wf) x

theorem occurrenceWF (wf : WellFounded lt) : WellFounded (fun o p : sys.Occ => lt (sys.tag o) (sys.tag p)) := InvImage.wf sys.tag wf

/-- The local coordinate relation decreases the selected package root,
not the abstract tree. In particular a bank entry need not already be
correct in all packages at the current class. -/
noncomputable def localAt [DecidableEq I] [DecidableRel lt] (b : I)
    (rep : ClosedTm g L → ClassTree wf b → Prop) : sys.Occ → ClosedTm g PL → ClassTree wf b → Prop :=
  (occurrenceWF sys wf).fix (C:=fun _ => ClosedTm g PL → ClassTree wf b → Prop) (fun o lower p t =>
    if sys.tag o=b then rep (plTop p) t
    else if h : lt b (sys.tag o) then
      let c := sys.child o b h
      ∀ k : ClosedTm g CN, NumRep (sys.label b) k.term →
        let q := wApply ((plBank p).app k) (sys.package c) (PLG _ _) (LG _ _)
        lower c (sys.childLess o b h) q t
    else False)

def suiteAt [DecidableEq I] [DecidableRel lt] (b : I) (below : ∀ c,lt c b→RepSuite wf sys c) : RepSuite wf sys b :=
  let tr := treeRep wf sys b below
  let lr := localAt wf sys b tr
  ⟨tr,lr,fun w t => ∀ o,sys.contains o b → lr o (wApply w (sys.package o) (PLG _ _) (LG _ _)) t⟩

/-- Exact mutual dependency order from the paper: the smaller classes
are complete, then raw-tree recursion, then smaller package roots,
then the global quantifier. -/
noncomputable def representations [DecidableEq I] [DecidableRel lt] (b : I) : RepSuite wf sys b :=
  wf.fix (C:=RepSuite wf sys) (fun c below => suiteAt wf sys c below) b

theorem representationsEq [DecidableEq I] [DecidableRel lt] (b : I) :
    representations wf sys b = suiteAt wf sys b (fun c _ => representations wf sys c) := by
  unfold representations
  rw [WellFounded.fix_eq]

#print axioms rawRep
#print axioms localAt
#print axioms representations
end NativeLongAsk.IterativeCollapseTerms.Abstract
