import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeBranchReductions
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
universe u
namespace NativeLongAsk.IterativeCollapseTerms.Abstract

/-- Intrinsically well-founded trees; a higher branch receives a
member of its declared smaller class, not an ordinal or term code. -/
inductive RawTree (I : Type u) (D : I → Type u) : Type u where
  | zero : RawTree I D
  | succ : RawTree I D → RawTree I D
  | num : (Nat → RawTree I D) → RawTree I D
  | high (i : I) : (D i → RawTree I D) → RawTree I D

variable {I : Type u} {lt : I → I → Prop}

/-- Simultaneous formation of the class tree domains by genuine
well-founded recursion on the admitted tag order. -/
def ClassTree (wf : WellFounded lt) : I → Type u :=
  wf.fix (C:=fun _ => Type u) (fun a below => RawTree {b : I // lt b a} (fun b => below b.val b.property))

theorem classTreeEq (wf : WellFounded lt) (a : I) :
    ClassTree wf a = RawTree {b : I // lt b a} (fun b => ClassTree wf b.val) := by
  unfold ClassTree
  rw [WellFounded.fix_eq]

def ClassTree.unroll (wf : WellFounded lt) {a : I} (t : ClassTree wf a) :
    RawTree {b : I // lt b a} (fun b => ClassTree wf b.val) := cast (classTreeEq wf a) t

def ClassTree.roll (wf : WellFounded lt) {a : I}
    (t : RawTree {b : I // lt b a} (fun b => ClassTree wf b.val)) : ClassTree wf a := cast (classTreeEq wf a).symm t
@[simp] theorem ClassTree.unrollRoll (wf : WellFounded lt) {a : I}
    (t : RawTree {b : I // lt b a} (fun b => ClassTree wf b.val)) : (roll wf t).unroll wf = t := by simp [roll,unroll]
@[simp] theorem ClassTree.rollUnroll (wf : WellFounded lt) {a : I} (t : ClassTree wf a) :
    roll wf (t.unroll wf) = t := by simp [roll,unroll]

variable (wf : WellFounded lt)
def ClassTree.zero (a : I) : ClassTree wf a := roll wf .zero
def ClassTree.succ {a : I} (t : ClassTree wf a) : ClassTree wf a := roll wf (.succ (t.unroll wf))
def ClassTree.num {a : I} (f : Nat → ClassTree wf a) : ClassTree wf a := roll wf (.num (fun n => (f n).unroll wf))
def ClassTree.high {a b : I} (h : lt b a) (f : ClassTree wf b → ClassTree wf a) : ClassTree wf a :=
  roll wf (.high ⟨b,h⟩ (fun t => (f t).unroll wf))
def ClassTree.one (a : I) : ClassTree wf a := succ wf (zero wf a)

/-- Cumulative change of containing class, preserving the actual
small-domain type at every higher branch. -/
def RawTree.reclass {a b : I} (inc : ∀ x, lt x a → lt x b) :
    RawTree {x : I // lt x a} (fun x => ClassTree wf x.val) →
    RawTree {x : I // lt x b} (fun x => ClassTree wf x.val)
  | .zero => .zero
  | .succ t => .succ (reclass inc t)
  | .num f => .num (fun n => reclass inc (f n))
  | .high i f => .high ⟨i.val,inc i.val i.property⟩ (fun x => reclass inc (f x))
def ClassTree.reclass {a b : I} (inc : ∀ x, lt x a → lt x b) (t : ClassTree wf a) : ClassTree wf b :=
  roll wf (RawTree.reclass wf inc (t.unroll wf))

/-- Addition is the ordinary right-tree fold; no order comparison or
proof listing appears in this operation. -/
def RawTree.add {J : Type u} {D : J→Type u} (x : RawTree J D) : RawTree J D → RawTree J D
  | .zero => x
  | .succ t => .succ (add x t)
  | .num f => .num (fun n => add x (f n))
  | .high i f => .high i (fun t => add x (f t))
def ClassTree.add {a : I} (x y : ClassTree wf a) : ClassTree wf a :=
  roll wf (RawTree.add (x.unroll wf) (y.unroll wf))
def ClassTree.repeatTree {a : I} (x : ClassTree wf a) : Nat → ClassTree wf a
  | 0 => zero wf a
  | n+1 => add wf (repeatTree x n) x

/-- One induction on the actual raw input tree computes all collapse
coordinates simultaneously. At a collapsed higher node the already
folded callback is iterated a finite number of times at its own class. -/
noncomputable def collapseRaw [DecidableRel lt] (seed : ∀ j,ClassTree wf j) {a : I} :
    RawTree {b : I // lt b a} (fun b => ClassTree wf b.val) → ∀ j,ClassTree wf j :=
  RawTree.rec (motive:=fun _ => ∀ j,ClassTree wf j)
    seed
    (fun _ folded j => ClassTree.num wf (fun n => ClassTree.repeatTree wf (folded j) (n+1)))
    (fun _ folded j => ClassTree.num wf (fun n => folded n j))
    (fun b _ folded j => if h : lt b.val j then ClassTree.high wf h (fun t => folded t j)
      else ClassTree.num wf (fun n => folded (Nat.rec (ClassTree.one wf b.val) (fun _ x => folded x b.val) n) j))

noncomputable def collapse [DecidableRel lt] (seed : ∀ j,ClassTree wf j) {a : I} (t : ClassTree wf a) (j : I) : ClassTree wf j :=
  collapseRaw wf seed (t.unroll wf) j

#print axioms ClassTree
#print axioms ClassTree.reclass
#print axioms collapse
end NativeLongAsk.IterativeCollapseTerms.Abstract
