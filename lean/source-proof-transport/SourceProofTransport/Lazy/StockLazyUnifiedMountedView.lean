import SourceProofTransport.Lazy.StockLazyUnifiedLiteralFront

set_option warningAsError true
namespace StockLazyUnifiedFront.ScopeCredit
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle View)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockLazyLogicalPlan (Route routeIndices)
open StockCanonicalArc (Wanted)
open StockScopeReady (mapFrame)

variable {R : Root} {k : Nat} {hk : 1 < k}

theorem paint_thin_indices {F J : Frame} (B : StockScopeReady.Ren k) (map : ThinMap F J) :
    routeIndices (StockScopeReady.thinMap B map) = routeIndices map := by
  induction map with
  | nil => rfl
  | cons read tail ih =>
    change read.slot :: routeIndices (StockScopeReady.thinMap B tail) = read.slot :: routeIndices tail
    rw [ih]

/-- The same original child Handle, actual mapped projection, and no
reconstruction of the route from its signed target. -/
structure MountedView {A F : Frame} (v : View R k A) (m : Mount k A F) (hk : 1 < k) where
  childFrame : Frame
  childMount : Mount k v.canonical childFrame
  projection : ThinMap F childFrame
  exactSlots : routeIndices projection = routeIndices v.pull
  actual : revealHead hk (m.install (Code.view v)) =
    .rule (.thin projection (childMount.install (Code.authored v.h)))

noncomputable def mounted_view {A F : Frame} (v : View R k A) (m : Mount k A F) :
    MountedView v m hk := by
  induction m with
  | named => exact ⟨_,.named _,v.pull,rfl,rfl⟩
  | paint B parent ih =>
    let e := ih v
    refine ⟨_,.paint B e.childMount,StockScopeReady.thinMap B e.projection,?_,?_⟩
    · exact (paint_thin_indices B _).trans e.exactSlots
    · change (revealHead hk (parent.install (Code.view v))).paint B = _
      rw [e.actual]
      rfl
  | cast e parent ih =>
    cases e
    let e := ih v
    refine ⟨_,e.childMount,e.projection,e.exactSlots,?_⟩
    change (revealHead hk (parent.install (Code.view v))).cast rfl = _
    rw [e.actual]
    rfl

theorem mounted_route_indices {A F : Frame} (h : Handle R k A) (W : Wanted)
    (d : Route R k A h W) (m : Mount k d.roof F) :
    StockCanonicalArc.incidence h.source.cursor.ctx h.source.header W.arc =
      some (routeIndices (mounted_view (hk:=hk) d.view m).projection) := by
  rw [(mounted_view (hk:=hk) d.view m).exactSlots]
  exact d.inherited

/-- There is a genuine Thin command from the mounted View to its own
original child under the authored projected environment. The proof
call uses only strict original child syntax, not any runtime cursor rank. -/
theorem mounted_original_route_recursive (parent : FundamentalTask R k hk)
    {A C F : Frame} (h : Handle R k A) (W : Wanted)
    (d : Route R k A h W) (m : Mount k d.roof F)
    (g : Env (Code R k) k C F) (world : OccurrenceEnv hk g)
    (authorLayer : parent.index.1 = 1)
    (smaller : StockLogicalBase.sourceHeight W.authoredChild < parent.index.2)
    (ih : StructuralIH parent) :
    accessible hk (.exec (m.install (.view d.view)) g) := by
  let exactView := mounted_view (hk:=hk) d.view m
  apply actual_thin_world _ exactView.projection (exactView.childMount.install (.authored d.view.h))
    g world exactView.actual
  intro projected
  apply recursive_scoped_call parent d.view.h exactView.childMount _ projected authorLayer _ ih
  rw [d.child]
  exact smaller

#print axioms mounted_view
#print axioms mounted_route_indices
#print axioms mounted_original_route_recursive
end StockLazyUnifiedFront.ScopeCredit

