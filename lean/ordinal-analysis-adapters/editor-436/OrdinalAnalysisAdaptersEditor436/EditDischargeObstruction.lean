import GuardedSequentEditor.Patch.CheckedEdit

/-! A successful literal caller-supplied source edit is not necessarily
a discharge of the selected cut. This negative control concerns the
actual patch checker, not an automatic elimination strategy. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersEditor436.EditDischargeObstruction
open Z3Source
open StockSponsor.Live.Gentzen (Input)
open StockIndexedSourceScopedRoute (lookupScope)
open GuardedSequentEditor.Patch

def oldCut : Pf := .cut .bot (.wkR .bot (.id .bot)) (.wkL .bot (.id .bot))
def replacementCut : Pf :=
  .cut .bot (.wkR .bot (.wkR .bot .botL)) (.wkL .bot (.id .bot))

def oldInput : Input 2 :=
  ⟨by decide,⟨Ctx.z2,.wkL .bot oldCut⟩,rfl,⟨[.bot,.bot],[.bot]⟩,by decide⟩
def changedInput : Input 2 :=
  ⟨by decide,⟨Ctx.z2,.wkL .bot replacementCut⟩,rfl,⟨[.bot,.bot],[.bot]⟩,by decide⟩

def cutAt {k : Nat} (i : Input k) (a : Site) : Prop :=
  ∃ Γ b l r, lookupScope i.root a = some (Γ,Pf.cut b l r)

theorem oldOwed : cutAt oldInput [0] :=
  ⟨Ctx.z2,.bot,.wkR .bot (.id .bot),.wkL .bot (.id .bot),rfl⟩

theorem newOwed : cutAt changedInput [0] :=
  ⟨Ctx.z2,.bot,.wkR .bot (.wkR .bot .botL),.wkL .bot (.id .bot),rfl⟩

theorem actualChange :
    ∃ e : Edit oldInput [0] replacementCut,
      issue oldInput [0] replacementCut = some e ∧ e.after = changedInput := by
  have h : (issue oldInput [0] replacementCut).map (fun e => e.after) = some changedInput := rfl
  exact Option.map_eq_some_iff.mp h

/-- Not every accepted syntactically changing edit removes the exact
cut constructor at its nominated source site. -/
theorem notEveryChangingEditDischarges :
    ¬ ∀ (i : Input 2) (a : Site) (r : Pf) (e : Edit i a r),
      issue i a r = some e → i.root.original ≠ e.after.root.original →
      cutAt i a → ¬ cutAt e.after a := by
  intro h
  obtain ⟨e,he,hafter⟩ := actualChange
  apply h oldInput [0] replacementCut e he
  · rw [hafter]; decide
  · exact oldOwed
  · rw [hafter]; exact newOwed

#print axioms actualChange
#print axioms notEveryChangingEditDischarges
end OrdinalAnalysisAdaptersEditor436.EditDischargeObstruction
