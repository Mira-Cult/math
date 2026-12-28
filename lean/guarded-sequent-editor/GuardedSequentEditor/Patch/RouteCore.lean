import GuardedSequentEditor.Patch.SourceZipper
import GuardedSequentEditor.Occurrence.ScopedRoute

/-! Exact generic source zipper/route laws, factored out of CheckedEdit.
These require neither an admitted whole root nor any replacement proof. -/
set_option autoImplicit false
namespace GuardedSequentEditor.Patch
open Z3Source
open StockIndexedSourceScopedRoute (scopedChild lookupScope)
open LaverNativeSourcePatch

theorem scopedFill (c : Ctx) (f : Frame) (q : Pf) :
    scopedChild (c,fill f q) (index f) = some (childCtx c f,q) := by
  cases f <;> rfl

theorem lookupFill (c : Ctx) (fs : List Frame) (q : Pf) :
    lookupScope ⟨c,fillPath fs q⟩ (site fs) = some (pathCtx c fs,q) := by
  induction fs generalizing c with
  | nil => rfl
  | cons f fs ih =>
    change List.foldlM scopedChild (c,fill f (fillPath fs q)) (index f :: site fs) = _
    simp only [List.foldlM, scopedFill]
    exact ih (childCtx c f)

theorem extractLookup {c : Ctx} {p q : Pf} {a : Site} {fs : List Frame}
    (h : extractPath p a = some (fs,q)) :
    lookupScope ⟨c,p⟩ a = some (pathCtx c fs,q) := by
  obtain ⟨r,s⟩ := extract_sound h
  rw [←r,←s]
  exact lookupFill c fs q

#print axioms scopedFill
#print axioms lookupFill
#print axioms extractLookup
end GuardedSequentEditor.Patch
