import OrdinalAnalysisAdaptersEditor436.EditDischargeObstruction
import OrdinalAnalysisAdaptersEditor436.StockEditProfile
import OrdinalAnalysisAdaptersEditor436.LiteralCutTransportObstruction
import OrdinalAnalysis.Compilation
import GuardedSequentEditor

set_option autoImplicit false
namespace OrdinalAnalysisAdaptersEditor436
open OrdinalAnalysis
open Z3Source
open StockTheoryLeafEnvelope (Root Cursor seek)
open StockSponsor.Live.Gentzen (Input)
open StockIndexedSourceScopedRoute (lookupScope)
open LaverNativeSourcePatch (pathCtx)
open GuardedSequentEditor.Patch

/-- Actual scoped source admission; no automatic normalization. -/
def sourceAdmission (k : Nat) :
    CheckedCompiler Root (fun _ => Input k)
      (fun r => 1 < k ∧ r.context.length = k ∧ (infer r.context r.original).isSome = true)
      (fun r i => i.root = r) where
  compile := GuardedSequentEditor.Source.admit k
  exact := GuardedSequentEditor.Source.admissionExact
  sound := fun _ _ h => GuardedSequentEditor.Source.origin h

structure Request (k : Nat) where
  input : Input k
  site : Site
  replacement : Pf

/-- Exact local edit checker, for a caller-supplied replacement.
The retained input and replacement have the same checked local premise,
and the new full proof retains its original context, sequent, goal,
and authored selected occurrence. -/
def editCompiler (k : Nat) :
    CheckedCompiler (Request k)
      (fun r => Edit r.input r.site r.replacement)
      (fun r => Nonempty (Edit r.input r.site r.replacement))
      (fun r e =>
        e.after.root.context = r.input.root.context ∧
        e.after.sequent = r.input.sequent ∧ e.after.goal = r.input.goal ∧
        lookupScope r.input.root r.site = some (pathCtx r.input.root.context e.frames,e.old) ∧
        lookupScope e.after.root r.site = some (pathCtx r.input.root.context e.frames,r.replacement)) where
  compile r := issue r.input r.site r.replacement
  exact r := issueExact r.input r.site r.replacement
  sound _ e _ := ⟨e.sameContext,e.sameSequent,e.sameGoal,e.beforeLookup,e.afterLookup⟩

theorem editOrigin {k : Nat} {r : Request k} (e : Edit r.input r.site r.replacement)
    {c : Cursor} (h : seek r.input.root r.site = some c) :
    c.ctx = pathCtx r.input.root.context e.frames ∧ c.proof = e.old :=
  e.originOfSeek h

#print axioms sourceAdmission
#print axioms editCompiler
#print axioms editOrigin
end OrdinalAnalysisAdaptersEditor436
