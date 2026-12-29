import SourceProofTransport.Indexed.StockIndexedUnifiedPRSourceLoad

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRSourceDepth
open Z3Source
open StockTheoryLeafEnvelope (Root Cursor move moveWith seek)
open StockIndexedUnifiedPRSourceArena (Locator)
open StockIndexedUnifiedPRSourceLoad (StaticRoute immediate loadPaths loadedStatic)
open StockLogicalBase (sourceHeight)

theorem seekOne {R : Root} {p : Site} {a : Nat} {u v : Cursor}
    (old : seek R p = some u) (next : seek R (p++[a]) = some v) : move u a = some v := by
  unfold seek at old next
  cases m : infer R.context R.original with
  | none => simp [m] at old
  | some q =>
    simp only [m] at old next
    let start : Cursor := ⟨R.context,[],[],R.original,[]⟩
    change List.foldlM move start p = some u at old
    change List.foldlM move start (p++[a]) = some v at next
    rw [List.foldlM_append,old] at next
    simpa [List.foldlM] using next

theorem moveHeight {u v : Cursor} {arm : Nat} {h : Unit → Option Seq}
    (e : moveWith h u arm = some v) : sourceHeight v.proof < sourceHeight u.proof := by
  rcases u with ⟨ctx,src,dst,p,b⟩
  cases m : h () <;> cases p <;> cases arm with
  | zero =>
    simp [moveWith,m] at e <;> subst v <;> simp [sourceHeight] <;> omega
  | succ arm =>
    cases arm <;> simp [moveWith] at e <;> subst v <;> simp [sourceHeight] <;> omega

def depth {R : Root} {k : Nat} (x : Locator R k) : Nat := sourceHeight x.2.source.cursor.proof

def Parent {R : Root} {k : Nat} (x y : Locator R k) : Prop :=
  ∃ arm : Nat, y.2.source.path = x.2.source.path++[arm]

theorem parentHeight {R : Root} {k : Nat} (x y : Locator R k) (h : Parent x y) : depth y < depth x := by
  obtain ⟨arm,eq⟩ := h
  have py : seek R (x.2.source.path++[arm]) = some y.2.source.cursor := by
    rw [← eq]
    exact y.2.source.original
  have next := seekOne x.2.source.original py
  exact moveHeight next

theorem depthPositive {R : Root} {k : Nat} (x : Locator R k) : 0 < depth x := by
  unfold depth
  cases x.2.source.cursor.proof <;> simp [sourceHeight]

/-- Local constructor proof obligation, independent of any runtime.
Only original descriptor references matter; scopes paint them rather
than allocating new source nodes. -/
def ChildLink {R : Root} {k : Nat} (hk : 1 < k) : Prop :=
  ∀ x y : Locator R k, y ∈ immediate hk x → Parent x y

theorem routeDepth {R : Root} {k : Nat} {hk : 1 < k} {x y : Locator R k} {n : Nat}
    (parents : ChildLink (R:=R) hk) (r : StaticRoute hk x n y) :
    n + depth y ≤ depth x := by
  induction r with
  | zero => simp
  | @cons src h dest n picked route ih =>
    have edge := parentHeight src h (parents src h picked)
    omega

theorem sourceFuel {R : Root} {k : Nat} {hk : 1 < k} {x y : Locator R k} {n : Nat}
    (parents : ChildLink (R:=R) hk) (r : StaticRoute hk x n y) :
    y ∈ loadPaths hk (depth x) x := by
  have h := routeDepth parents r
  exact loadedStatic r (depth x) (by omega)

/-- Direct finite prefix version does not require a blanket theorem
about all original heads; supply the local Parent receipts only. -/
inductive ParentRoute {R : Root} {k : Nat} (hk : 1 < k) :
    Locator R k → Nat → Locator R k → Prop where
  | zero (h : Locator R k) : ParentRoute hk h 0 h
  | step {x y z : Locator R k} {n : Nat} :
      y ∈ immediate hk x → Parent x y → ParentRoute hk y n z → ParentRoute hk x (n+1) z

theorem exactSourceFuel {R : Root} {k : Nat} {hk : 1 < k} {x y : Locator R k} {n : Nat}
    (r : ParentRoute hk x n y) : StaticRoute hk x n y ∧ n+depth y ≤ depth x := by
  induction r with
  | zero h => exact ⟨.zero h,by simp⟩
  | @step x y z n sel h _ ih =>
    have smaller := parentHeight x y h
    exact ⟨.cons sel ih.1,by omega⟩

#print axioms moveHeight
#print axioms sourceFuel
#print axioms exactSourceFuel
end StockIndexedUnifiedPRSourceDepth
