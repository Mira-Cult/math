import StockSponsorSourceLocateInit

/-! Lift an exact genuine source-step projection through the packed fold.
States and route are the original host typed law; no replacement step
or proof material is consulted by the PR traversal. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsorSourceLocateBridge
open Z3Source
open StockTheoryLeafEnvelope (Root Cursor seek move)
open StockSponsor.Static
open StockSponsorSourceRoofStep (State)
open StockSponsorSourceLocate (step)
open StockSponsorSourceLocateInit (locateWith)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (root)
open Aperture.Bridge (PR test)
open Aperture.Code (unary)
open StockIndexedUnifiedPRScaffold (vec)

def Projects (f : Cursor → State) : Prop :=
  ∀ {a b : Cursor} {i : Nat}, move a i = some b → step (f a) i = some (f b)

theorem through {f : Cursor → State} (law : Projects f)
    {a b : Cursor} {p : List Nat} (h : p.foldlM move a = some b) :
    p.foldlM step (f a) = some (f b) := by
  induction p generalizing a with
  | nil => cases h; rfl
  | cons i p ih =>
    simp only [List.foldlM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨m,edge,run⟩ := h
    rw [List.foldlM_cons,law edge]
    exact ih run

theorem exact {f : Cursor → State} (law : Projects f) (seed : PR 1)
    {R : Root} {p : List Nat} {N : Cursor} (need : seek R p = some N)
    (start : f ⟨R.context,[],[],R.original,[]⟩ =
      (R.original,R.context,[],unary seed (root R))) :
    test (locateWith seed) (root R) (vec p) = code (f N)+1 := by
  unfold seek at need
  cases h : infer R.context R.original with
  | none => simp [h] at need
  | some q =>
    simp only [h,Option.bind_eq_bind,Option.bind_some] at need
    rw [StockSponsorSourceLocateInit.run,← start,through law need]
    rfl

#print axioms exact
end StockSponsorSourceLocateBridge
