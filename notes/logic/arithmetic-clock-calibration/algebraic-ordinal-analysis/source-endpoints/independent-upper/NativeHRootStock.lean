import NativeHFundamental
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
open Aperture.MarkerAddress
noncomputable section

theorem hRootRelated (B : Base) (t : NativeLongAsk.Term) (a : HType)
    (ht : HTyped B.level (fun _ => 0) [] t a) (hscope : tmScoped 0 0 t) :
    ∃ C, CComp (B:=B) C (Aperture.PRA.lit (tmCode t)) := by
  obtain ⟨ρ,hρ⟩ := defaultTyEnv B
  obtain ⟨σ,hσ⟩ := defaultTmEnv B
  obtain ⟨A,hA⟩ := churchCandidateExists B
  let η : Nat → Nat := fun _ => A
  let ctx : Nat → Nat := fun _ => 0
  have hctx : ∀ i, Admitted B (ctx i) := fun _ => admittedZero B
  have hη : HEnv B ctx η := fun _ => churchCandidateClosed A hA
  have ⟨ea,ha⟩ := hTypedWell ht hctx
  obtain ⟨C,_,hC⟩ := hMeaningExists ctx η a ha hη
  have hrel : HRelatedEnv [] η σ := by
    intro i b h
    cases i <;> simp at h
  have h := hFundamental ht hctx ρ σ η hρ hσ hη hrel C hC
  rw [tmInstScopedModel _ _ _ _ _ hscope] at h
  exact ⟨C,h⟩

theorem hRootHenkinTerminates {k : Nat} (h : 2 ≤ k) (M : Henkin k)
    (t : NativeLongAsk.Term) (a : HType) (ht : HTyped k (fun _ => 0) [] t a)
    (hscope : tmScoped 0 0 t) (qu : PR 1) :
    Terminates M (beforeCodePR (canonicalI qu) (tmCode t)) := by
  let B : Base := ⟨k,h,M⟩
  obtain ⟨C,hC⟩ := hRootRelated B t a ht hscope
  exact ccompToLiteralOrder qu _ _ hC

/-- Independent same-grade upper bound for every fixed syntactically
closed native root in the finite-kind ladder. The source theory is the
literal Z_k Stock calculus: no imported operational calibration,
well-foundedness assumption, or semantic premise appears. The finite
kind n may be used exactly when its source sort n+1 is below k.
This is proof existence, not a materialized derivation generator. -/
theorem hRootStock {k : Nat} (hk : 2 ≤ k) (t : NativeLongAsk.Term) (a : HType)
    (ht : HTyped k (fun _ => 0) [] t a) (hscope : tmScoped 0 0 t) (qu : PR 1) :
    ∃ p : Pf, infer (Ctx.empty k) p = some ⟨[],[WO (formula (beforeCodePR (canonicalI qu) (tmCode t)))]⟩ :=
  (iffStock _ hk).mpr (fun M => hRootHenkinTerminates hk M t a ht hscope qu)

#print axioms hRootRelated
#print axioms hRootStock
end
end NativeLongAsk.FinitePlan.Numeric
