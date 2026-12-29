import SourceProofTransport.Sponsor.StockSponsorWriter

/-!
**Search terms** · adequate source fuel | prepaid lexical closures |
original atlas depth | retained bodies | structural source quote
-/

set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle Leaf)
open StockLazyUnifiedFront
open StockLazyUnifiedCommand (Instr Cmd readyHead codeTransport)
open StockLazyUnifiedCell (Cell Env Kont)
open StockLazyLogicalPlan (routeIndices)
open StockIndexedCutTree.Full (ILine)

variable {R : Root} {k : Nat} {C F D : Frame}

open StockIndexedUnifiedPRSourceArena (Locator)
open StockIndexedUnifiedPRSourceLoad (codeRefs recipeRefs instrRefs immediate)
open StockIndexedUnifiedPRSourceDepth (depth depthPositive parentHeight)
open StockIndexedUnifiedPRSourceCover (allChildren immediateMatches)
open StockIndexedUnifiedPRSourcePlan (headRefs)
open StockLazyQuantRun (Recipe)

variable {u v : Locator R k → Plan}

theorem recipe_congr (r : Recipe R k F) (agree : ∀ x ∈ recipeRefs r, u x = v x) :
    recipe u r = recipe v r := by
  induction r with
  | view w => exact congrArg _ (agree _ List.mem_cons_self)
  | _ => simp only [recipe]; congr 1; exact (by apply_assumption; exact agree)

theorem outer_congr (hk : 1 < k) (p : Code R k F) (agree : ∀ x ∈ codeRefs p, u x = v x) :
    outer hk u p = outer hk v p := by
  induction p with
  | authored => exact agree _ List.mem_cons_self
  | view => exact congrArg _ (agree _ List.mem_cons_self)
  | recipe => exact recipe_congr _ agree
  | sleeve _ _ ih => exact congrArg _ (ih agree)
  | fork _ _ _ _ _ l r ih jh =>
    simp only [outer,ih (fun x m => agree x (List.mem_append_left (codeRefs r) m)),
      jh (fun x m => agree x (List.mem_append_right (codeRefs l) m))]
  | paint _ _ ih | cast _ _ ih => exact ih agree
  | guard | ready => rfl

theorem instruction_congr (hk : 1 < k) (i : Instr (Code R k) k F)
    (agree : ∀ x ∈ instrRefs i, u x = v x) :
    instruction (outer hk u) i = instruction (outer hk v) i := by
  cases i <;> simp only [instruction,instrRefs] at *
  case cut l r =>
    rw [outer_congr hk l (fun x m => agree x (List.mem_append_left _ m)),
        outer_congr hk r (fun x m => agree x (List.mem_append_right _ m))]
  case andF l r =>
    rw [outer_congr hk l (fun x m => agree x (List.mem_append_left _ m)),
        outer_congr hk r (fun x m => agree x (List.mem_append_right _ m))]
  all_goals first | rfl | rw [outer_congr hk _ agree]

theorem head_congr (hk : 1 < k) (t : Head R k F) (agree : ∀ x ∈ headRefs t, u x = v x) :
    head hk (outer hk u) t = head hk (outer hk v) t := by
  cases t with
  | rule i => exact instruction_congr hk _ agree
  | _ => rfl

theorem immediate_lt (hk : 1 < k) (x y : Locator R k) (h : y ∈ headRefs (originalHead hk x.2)) :
    depth y < depth x :=
  parentHeight _ _ (allChildren hk _ _ ((immediateMatches hk x).symm ▸ h))

theorem stable_at_depth (hk : 1 < k) (x : Locator R k) (n m : Nat)
    (hn : depth x ≤ n) (hm : depth x ≤ m) : atDepth hk n x = atDepth hk m x := by
  induction n generalizing m x with
  | zero => have h := depthPositive x; omega
  | succ n ih =>
    cases m with
    | zero => have h := depthPositive x; omega
    | succ m =>
      rw [atDepth,atDepth]
      apply head_congr
      intro y h
      have below := immediate_lt hk x y h
      exact ih _ _ (by omega) (by omega)

/-- At *every* original source occurrence the very same displayed
budget has its complete expansion. No zero-fuel clause is needed. -/
theorem authored_eq (hk : 1 < k) (x : Locator R k) :
    authored hk x = head hk (write hk) (originalHead hk x.2) := by
  have e := stable_at_depth hk x (depth x) (depth x + 1) (Nat.le_refl _) (Nat.le_succ _)
  unfold authored
  rw [e,atDepth]
  apply head_congr
  intro y h
  exact stable_at_depth hk y _ _ (Nat.le_of_lt (immediate_lt hk x y h)) (Nat.le_refl _)

#print axioms stable_at_depth
#print axioms authored_eq

end StockSponsor
