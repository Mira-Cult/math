import OrdinalAnalysisAdaptersPAClockReflection436.PRGraphSoundModel
/-! The converse of the already published arbitrary-model beta slot
soundness theorem. The actual PR quotient produces the bounded receipt
for the original literal beta syntax. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
namespace PALogic.PRRepresentation.Model
open PALogic.Spec.PA PALogic.Spec.TraceEncoding
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.Model.General
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable
local notation "H" => General.Form.holds
local notation "V" => termValueM
local notation "E" => General.Env M

theorem betaComplete (b c idx out : Term) (e : E)
    (hb : 11∉b.vars) (hc : 11∉c.vars) (hi : 11∉idx.vars) (ho : 11∉out.vars)
    (h : betaReadM (V e b) (V e c) (V e idx)=V e out) :
    H e (betaForm b c idx out) := by
  unfold betaForm
  apply (andH _ _ _).mpr
  let m:=Term.add (.num 1) (.mul (.add idx (.num 1)) c)
  have fm : 11∉m.vars := by simp [m,Term.vars,Term.num,hc,hi]
  have fb : 11∉(Term.succ b).vars := hb
  have et : V e m=betaModM (V e c) (V e idx) := by
    simp only [m,termValueM,valueNum]
    change S Z ⊕ₚ timesM (V e idx ⊕ₚ S Z) (V e c)=S (timesM (S (V e idx)) (V e c))
    rw [addS,addZ,addComm (S Z),addS,addZ]
  let B:=V e b
  let N:=betaModM (V e c) (V e idx)
  let q:=quotM B N
  have nz : N≠Z := Equations.nz _
  have read : remM B N=V e out := h
  have rd : V e out<ₚN := read ▸ remBound B N nz
  constructor
  · change V e out<ₚV e m
    rw [et]
    exact rd
  · apply (bExH 11 (.succ b) _ e fb).mpr
    refine ⟨q,?_,?_⟩
    · change q<ₚS B
      have posN : O≤ₚN := by
        change S Z≤ₚS (timesM (S (V e idx)) (V e c))
        exact leSucc (leZ _)
      have le := mulMLe O N q posN
      rw [mulMOneLeft,mulMComm N q] at le
      exact leSucc (leTrans le (by
        have hq := leParts (timesM q N) (remM B N)
        rwa [quotRem] at hq))
    · change V (e.update 11 q) b=timesM (V (e.update 11 q) (.var 11)) (V (e.update 11 q) m) ⊕ₚ V (e.update 11 q) out
      rw [eval_update_of_not_mem _ _ _ _ hb,eval_update_of_not_mem _ _ _ _ fm,
        eval_update_of_not_mem _ _ _ _ ho,et]
      change B=timesM q N⊕ₚV e out
      rw [←read,quotRem]

theorem betaExactM (b c idx out : Term) (e : E)
    (hb : 11∉b.vars) (hc : 11∉c.vars) (hi : 11∉idx.vars) (ho : 11∉out.vars) :
    H e (betaForm b c idx out)↔betaReadM (V e b) (V e c) (V e idx)=V e out :=
  ⟨betaSound b c idx out e hb hc hi ho,betaComplete b c idx out e hb hc hi ho⟩

#print axioms betaExactM
end PALogic.PRRepresentation.Model
