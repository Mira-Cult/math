import OrdinalAnalysisAdaptersPAClockReflection436.TermCourse
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

def profileTermProof (d:TermSourceData)(P:TermContextProfile)(o e n f t:PR k):PR k:=
  two (d.profileCourse P) t (P.pack o e n f)

theorem profileTermProofValid (d:TermSourceData)(P:TermContextProfile)(o e n f t:PR k)(v:Fin k→M)
    (hd:d.Valid)(hb:d.Bounded (eval o v))(he:LowTerm o e v)
    (hn:eval n v≤ₚeval o v)(ht:at1 termHeightPR (eval t v)≠Z)(hlt:eval t v<ₚeval n v)
    (hs:SupportOk P.maskPR (eval n v) (eval t v) (P.liveData (eval f v))):
    VProof (eval (profileTermProof d P o e n f t) v)
      (eval (termSourceGoal o t e (P.context o e n f)) v) := by
  have henv:LowTerm (.proj 0:PR 2) (.proj 1) (push (eval o v) (push (eval e v) Fin.elim0)):=by
    refine ⟨?_,fun y hy=>?_⟩
    · rw [Equations.proj];exact he.1
    · simp only [Equations.proj] at hy ⊢
      exact he.2 _ hy
  have h:=profileTermCourseValid d P hd (eval o v) (eval e v) (eval n v) (eval f v) (eval t v) hb henv hn ht hlt hs
  rw [profileTargetRead P o t e n f v he.1 ht] at h
  rw [profileTermProof,twoE,profilePackRead]
  exact h
#print axioms profileTermProofValid
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
