import SourceProofTransport.Indexed.StockIndexedUnifiedPRSourceFork

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRSourceCover
open Z3Source RichGentzen StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle View Leaf)
open StockLazyUnifiedFront (originalHead Head thinView selectPlan)
open StockIndexedUnifiedPRSourceArena (Locator)
open StockIndexedUnifiedPRSourceLoad (immediate codeRefs instrRefs StaticRoute loadPaths)
open StockIndexedUnifiedPRSourceDepth (Parent ChildLink depth sourceFuel)
open StockIndexedUnifiedPRSourceStructural
open StockIndexedUnifiedPRSourcePlan (headRefs selectedRefs)
open StockIndexedUnifiedPRSourceFork

theorem throughView {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) (v : View R k F)
    (path : v.h.source.path = u.source.path++[0]) (y : Locator R k)
    (h : y ∈ instrRefs (thinView v)) : Parent (⟨F,u⟩ : Locator R k) y := by
  change y ∈ [⟨v.canonical,v.h⟩] at h
  obtain rfl := List.mem_singleton.mp h
  exact ⟨0,path⟩

theorem classifyTail {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) (y : Locator R k)
    (atCode : y ∈ headRefs
      (match StockLazyTerminal.prepare u with
      | some (.bot _ h) => .rule (.bot h)
      | some (.ident _ _ l r _) => .ident l r
      | none =>
        match Leaf.prepare u with
        | some q => .demand q (.named F)
        | none =>
          match selectPlan u with
          | some h => h
          | none => .uncompiled u (.named F))) :
    Parent (⟨F,u⟩ : Locator R k) y := by
  cases g : StockLazyTerminal.prepare u with
  | some z => cases z <;> simp [g,headRefs,instrRefs] at atCode
  | none =>
    cases l : Leaf.prepare u with
    | some m => simp [g,l,headRefs] at atCode
    | none =>
      cases ev : selectPlan u with
      | none => simp [g,l,ev,headRefs] at atCode
      | some h =>
        apply selectedRefs u h ev y
        simpa only [g,l,ev] using atCode

theorem immediateMatches {R : Root} {k : Nat} (hk : 1 < k) (x : Locator R k) :
    immediate hk x = headRefs (originalHead hk x.2) := by
  unfold immediate
  cases originalHead hk x.2 <;> rfl

set_option maxHeartbeats 1000000 in
/-- Complete local compiler edge test; this is source syntax, never a
statement that all stored closures or driven calls were already observed. -/
theorem allChildren {R : Root} {k : Nat} (hk : 1 < k) : ChildLink (R:=R) hk := by
  rintro ⟨F,u⟩ y h
  rw [immediateMatches] at h
  rcases u with ⟨⟨path,⟨ctx,src,dst,p,binders⟩,seen,q,checked⟩,height,frame,sorted⟩
  let make : Handle R k F := ⟨⟨path,⟨ctx,src,dst,p,binders⟩,seen,q,checked⟩,height,frame,sorted⟩
  suffices result : Parent (⟨F,make⟩ : Locator R k) y by exact result
  change y ∈ headRefs (originalHead hk make) at h
  -- Keep a name for the exact whole handle in each branch.  Only its
  -- immutable source proof is split, not its role/frame coordinates.
  cases p <;> rw [originalHead] at h
  case wkL a p => exact throughView _ _ (wkLPath _ a p rfl) _ h
  case wkR a p => exact throughView _ _ (wkRPath _ a p rfl) _ h
  case unfocusL i p => exact throughView _ _ (unfocusPath _ .left i p rfl) _ h
  case unfocusR i p => exact throughView _ _ (unfocusPath _ .right i p rfl) _ h
  case ctrL p => exact throughView _ _ (ctrLPath _ p rfl) _ h
  case ctrR p => exact throughView _ _ (ctrRPath _ p rfl) _ h
  case cut a l r => exact shellParents _ _ (cutPaths _ a l r rfl _ hk) _ h
  case andR l r => exact shellParents _ _ (andPaths _ l r rfl _) _ h
  all_goals exact classifyTail _ _ h

theorem everyStaticRouteFits {R : Root} {k : Nat} (hk : 1 < k) (x y : Locator R k) (n : Nat)
    (r : StaticRoute hk x n y) : y ∈ loadPaths hk (depth x) x :=
  sourceFuel (allChildren hk) r

#print axioms allChildren
#print axioms everyStaticRouteFits
end StockIndexedUnifiedPRSourceCover
