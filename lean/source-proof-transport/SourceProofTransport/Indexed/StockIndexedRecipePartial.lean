import SourceProofTransport.Indexed.StockIndexedScopedSelected

set_option autoImplicit false

namespace StockIndexedRecipePartial

open StockIndexedCutTree (Frame)
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)
open StockLazyQuantRun (Recipe)
open StockIndexedCutTree.Full (ITree)

def fill {R : Root} {k : Nat} {F : Frame} (r : Recipe R k F) :
    ITree k r.source.1 → ITree k F :=
  match r with
  | .view v => fun p => v.plug p
  | .notF a role target tail => fun p => .notF a role target (fill tail p)
  | .andT a b l r target tail => fun p => .andT a b l r target (fill tail p)
  | .notT a role target tail => fun p => .notT a role target (fill tail p)

theorem fillExact {R : Root} {k : Nat} {F : Frame} (r : Recipe R k F)
    (o : StockLazyRun.Realization R k) : fill r (o r.source.2) = r.eager o := by
  induction r with
  | view _ => rfl
  | notF a role target t ih => exact congrArg (ITree.notF a role target) ih
  | andT a b l r target t ih => exact congrArg (ITree.andT a b l r target) ih
  | notT a role target t ih => exact congrArg (ITree.notT a role target) ih

abbrev Partial (R : Root) (k : Nat) := ∀ {F : Frame}, Handle R k F → Option (ITree k F)

inductive Seen {R : Root} {k : Nat} {F : Frame} (r : Recipe R k F) where
  | pending : Seen r
  | arrived (p : ITree k r.source.1) (output : ITree k F) : Seen r

def selected {R : Root} {k : Nat} {F : Frame} (r : Recipe R k F)
    (material : Option (ITree k r.source.1)) : Seen r :=
  match material with
  | none => .pending
  | some p => .arrived p (fill r p)

def observe {R : Root} {k : Nat} {F : Frame} (r : Recipe R k F) (v : Partial R k) : Seen r :=
  selected r (v r.source.2)

theorem sameSingleSelectedBody {R : Root} {k : Nat} {F : Frame} (r : Recipe R k F)
    (v v' : Partial R k) (same : v r.source.2 = v' r.source.2) :
    observe r v = observe r v' := congrArg (selected r) same

namespace Actual
open StockLazyQuantRun.Smoke (sourceFamily)
open StockIndexedCutTree.Full.Graft.ScopedSelected (originalCode)
open StockIndexedCutTree.Full.Graft.ScopedSelected.Actual (ownLeaf actualCanReturn)

def actualRecipe := sourceFamily.code
def genuineBody : ITree 2 actualRecipe.source.1 :=
  ((originalCode ownLeaf).get actualCanReturn.2).val.2

theorem firstSelectionPending : selected actualRecipe none = .pending := rfl

theorem afterGenuinePublication :
    selected actualRecipe (some genuineBody) =
      .arrived genuineBody (fill actualRecipe genuineBody) := rfl

theorem publicationStable (v : Partial _ 2) (retained : v actualRecipe.source.2 = some genuineBody) :
    observe actualRecipe v = .arrived genuineBody (fill actualRecipe genuineBody) :=
  (congrArg (selected actualRecipe) retained).trans afterGenuinePublication

end Actual

#print axioms fillExact
#print axioms sameSingleSelectedBody
#print axioms Actual.firstSelectionPending
#print axioms Actual.afterGenuinePublication
#print axioms Actual.publicationStable
end StockIndexedRecipePartial
