import SourceProofTransport.Lazy.StockLazyUnifiedParametricScope
import SourceProofTransport.Lazy.StockLazyUnifiedMountedFresh

set_option warningAsError true
namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockLazyLogicalPlan (routeIndices)
open ScopedSem (Objects Stack eval visible)

variable {R : Root} {k : Nat} {hk : 1 < k}

/-- Pull an actual ordered child read back through the applied map.
This is a finite lookup of its physical slot, not a search by sign. -/
def reindexRead {F J : Frame} {r : Role} {a : Signed}
    (m : ThinMap F J) (h : Read J r a) : Read F r a := by
  cases m with
  | nil => have e := h.hit; simp at e
  | @cons label sign J p tail =>
    rcases h with ⟨n,hit⟩
    cases n with
    | zero =>
      have e : (⟨label,sign⟩ : Row) = ⟨r,a⟩ := Option.some.inj hit
      obtain ⟨rfl,rfl⟩ := Row.mk.inj e
      exact p
    | succ j => exact reindexRead tail ⟨j,hit⟩
termination_by structural m

theorem reindexed_slot {F J : Frame} {r : Role} {a : Signed}
    (m : ThinMap F J) (h : Read J r a) :
    (routeIndices m)[h.slot]? = some (reindexRead m h).slot := by
  induction m with
  | nil => have e := h.hit; simp at e
  | @cons label sign J p tail ih =>
    rcases h with ⟨n,hit⟩
    cases n with
    | zero =>
      have e : (⟨label,sign⟩ : Row) = ⟨r,a⟩ := Option.some.inj hit
      obtain ⟨rfl,rfl⟩ := Row.mk.inj e
      rfl
    | succ j => exact ih ⟨j,hit⟩

theorem pull_preserves_actual_cell {C F J : Frame} {r : Role} {a : Signed}
    (g : Env (Code R k) k C F) (m : ThinMap F J) (h : Read J r a) :
    (g.pull m).read h = g.read (reindexRead m h) := by
  induction m with
  | nil => have e := h.hit; simp at e
  | @cons label sign J p tail ih =>
    rcases h with ⟨n,hit⟩
    cases n with
    | zero =>
      have e : (⟨label,sign⟩ : Row) = ⟨r,a⟩ := Option.some.inj hit
      obtain ⟨rfl,rfl⟩ := Row.mk.inj e
      rfl
    | succ j => exact ih ⟨j,hit⟩

theorem pull_preserves_actual_candidate {C F J : Frame} {r : Role} {a : Signed}
    {g : Env (Code R k) k C F} (world : OccurrenceEnv hk g) (m : ThinMap F J) (h : Read J r a) :
    ((world.pull m).read h).candidate = (world.read (reindexRead m h)).candidate := by
  induction m with
  | nil => have e := h.hit; simp at e
  | @cons label sign J p tail ih =>
    rcases h with ⟨n,hit⟩
    cases n with
    | zero =>
      have e : (⟨label,sign⟩ : Row) = ⟨r,a⟩ := Option.some.inj hit
      obtain ⟨rfl,rfl⟩ := Row.mk.inj e
      rfl
    | succ j => exact ih ⟨j,hit⟩

theorem lift_preserves_actual_candidate {C F : Frame} {r : Role} {a : Signed}
    {g : Env (Code R k) k C F} (world : OccurrenceEnv hk g) (row : Row) (h : Read F r a) :
    ((world.lift row).read h).candidate = (world.read h).candidate := by
  induction world with
  | nil => have e := h.hit; simp at e
  | @cons F src p g head tail ih =>
    rcases h with ⟨n,hit⟩
    cases n with
    | zero =>
      have exact : src = ⟨r,a⟩ := Option.some.inj hit
      cases exact
      rfl
    | succ j => exact ih ⟨j,hit⟩

theorem future_preserves_actual_candidate {C D F : Frame} {r : Role} {a : Signed}
    {g : Env (Code R k) k C F} (world : OccurrenceEnv hk g) (w : Future C D) (h : Read F r a) :
    ((world.future w).read h).candidate = (world.read h).candidate := by
  induction w with
  | id => rfl
  | snoc u row ih => exact (lift_preserves_actual_candidate (world.future u) row h).trans ih

/-- In a mounted exact original View, the child reads the same
physical captured occurrence, with the same test even after ambient
lifting. This applies to exchanges and repeated references, not just
to monotone prefix maps. -/
theorem mounted_view_retains_candidate {C D A F : Frame} (v : StockLazyShellLocal.View R k A)
    (m : Mount k A F) {g : Env (Code R k) k C F}
    (world : OccurrenceEnv hk g) (w : Future C D) {r : Role} {a : Signed}
    (h : Read (mounted_view (hk:=hk) v m).childFrame r a) :
    let mp := (mounted_view (hk:=hk) v m).projection
    (((world.future w).pull mp).read h).candidate =
      (world.read (reindexRead mp h)).candidate := by
  let mp := (mounted_view (hk:=hk) v m).projection
  exact (pull_preserves_actual_candidate (world.future w) mp h).trans
    (future_preserves_actual_candidate world w (reindexRead mp h))

#print axioms pull_preserves_actual_cell
#print axioms future_preserves_actual_candidate
#print axioms mounted_view_retains_candidate
end StockLazyUnifiedFront.ScopeCredit

