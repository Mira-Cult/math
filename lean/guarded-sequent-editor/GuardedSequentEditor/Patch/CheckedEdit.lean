import GuardedSequentEditor.Source.Input
import GuardedSequentEditor.Patch.RouteCore

/-! Additive API across the exact historical scope route and the exact
later checked source zipper. A proposed replacement is supplied by the
caller; no automatic normalization or ordinal descent is asserted. -/
set_option autoImplicit false
namespace GuardedSequentEditor.Patch
open Z3Source
open StockTheoryLeafEnvelope (Root Cursor seek)
open StockSponsor.Live.Gentzen (Input)
open StockIndexedSourceScopedRoute (scopedChild lookupScope lookupExact)
open LaverNativeSourcePatch

structure Edit {k : Nat} (i : Input k) (a : Site) (replacement : Pf) where
  frames : List Frame
  old : Pf
  premise : Seq
  extracted : extractPath i.root.original a = some (frames,old)
  oldChecked : infer (pathCtx i.root.context frames) old = some premise
  newChecked : infer (pathCtx i.root.context frames) replacement = some premise

namespace Edit
variable {k : Nat} {i : Input k} {a : Site} {r : Pf}
def after (e : Edit i a r) : Input k :=
  ⟨i.level,⟨i.root.context,fillPath e.frames r⟩,i.len,i.sequent,
    (selected_patch e.extracted (e.oldChecked.trans e.newChecked.symm)).trans i.ok⟩

theorem sameSequent (e : Edit i a r) : e.after.sequent = i.sequent := rfl
theorem sameContext (e : Edit i a r) : e.after.root.context = i.root.context := rfl
theorem sameGoal (e : Edit i a r) : e.after.goal = i.goal := rfl

theorem beforeLookup (e : Edit i a r) :
    lookupScope i.root a = some (pathCtx i.root.context e.frames,e.old) :=
  extractLookup e.extracted

theorem afterLookup (e : Edit i a r) :
    lookupScope e.after.root a = some (pathCtx i.root.context e.frames,r) := by
  exact (congrArg (lookupScope e.after.root)
    (extract_sound e.extracted).2.symm).trans (lookupFill i.root.context e.frames r)

/-- When the original typed occurrence seeker succeeds, its exact authored
source context and subtree match this checked edit, without comparing
sequent or formula identities as substitutes for a route. -/
theorem originOfSeek (e : Edit i a r) {c : Cursor}
    (h : seek i.root a = some c) :
    c.ctx = pathCtx i.root.context e.frames ∧ c.proof = e.old := by
  have t := lookupExact h
  rw [e.beforeLookup] at t
  exact Prod.mk.inj (Option.some.inj t).symm

end Edit

def issue {k : Nat} (i : Input k) (a : Site) (r : Pf) : Option (Edit i a r) :=
  match e : extractPath i.root.original a with
  | none => none
  | some (fs,old) =>
    match oldOK : infer (pathCtx i.root.context fs) old with
    | none => none
    | some q =>
      if newOK : infer (pathCtx i.root.context fs) r = some q then
        some ⟨fs,old,q,e,oldOK,newOK⟩
      else none

theorem issueOfEdit {k : Nat} {i : Input k} {a : Site} {r : Pf}
    (e : Edit i a r) : issue i a r = some e := by
  rcases e with ⟨fs,old,q,h,oldOK,newOK⟩
  unfold issue
  split
  · rename_i e
    rw [h] at e
    contradiction
  · rename_i e
    have u := Option.some.inj (e.symm.trans h)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj u
    split
    · rename_i e
      rw [oldOK] at e
      contradiction
    · rename_i q' e
      have eq : q' = q := Option.some.inj (e.symm.trans oldOK)
      subst q'
      rw [dite_eq_left newOK]

theorem issueExact {k : Nat} (i : Input k) (a : Site) (r : Pf) :
    (issue i a r).isSome = true ↔ Nonempty (Edit i a r) := by
  constructor
  · intro h
    obtain ⟨e,_⟩ := Option.isSome_iff_exists.mp h
    exact ⟨e⟩
  · rintro ⟨e⟩
    rw [issueOfEdit e]
    rfl

#print axioms lookupFill
#print axioms extractLookup
#print axioms Edit.after
#print axioms Edit.afterLookup
#print axioms Edit.originOfSeek
#print axioms issueExact
end GuardedSequentEditor.Patch
