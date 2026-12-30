import StockSponsorPRAOriginalIndStencil

/-! Arbitrary-model scalar evaluation of the actual q25 compiled
selectors. Definitional equality links the stencils to existing code;
the proofs then use PR evaluation equations, never Rep.run on model data. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed.IndIngress
open Aperture.PRA
open Aperture.PRA.StockModelCutInferRow (input4)
open StockSponsor.Static (Rep args0 args1)
open StockSponsor.Static.IndStencil (baseTerm succTerm succCircuit)
open StockIndexedSourcePRLift (fullLiftPR)
open StockIndexedSourcePRSubst (fullSubPR)
open StockIndexedUnifiedPRTableAt (three)
open StockD4LeafInfer (four_actual)
open Z3Source (SortTy Tm Fm)

variable {X : Type} {u : X → Nat} {a : X → Fm}
variable {M : Type} [Ops M] [Model M]

theorem modelIndSort : ∀ x : M, at1 (Rep.sortNat (u := u)).out.pr x = Z := by
  intro x
  change at1 (StockSponsor.Static.K (u := u) 0).pr x = Z
  rw [Calc_K_M,lit_zero]

theorem modelIndTermZero (x : M) : at1 (baseTerm (u := u)).out.pr x = zeroTermWord := by
  change at1 (args1 0 (args0 (u := u) 1)).pr x = _
  rw [args1_M,args0_M] <;> rfl

theorem modelIndTermSucc (x : M) : at1 (succTerm (u := u)).out.pr x = succSlotTermWord := by
  change at1 (args1 0 (args1 2 (args1 0 (StockSponsor.Static.K (u := u) 0)))).pr x = _
  rw [args1_M,args1_M,args1_M,Calc_K_M,lit_zero] <;> rfl

theorem modelIndRawLift (aa : Rep u a) (s : Rep u (fun _ => SortTy.nat))
    {k : X → Nat} (kk : Rep u k) (x : M) :
    at1 (aa.Fm_lift s kk).out.pr x =
      at3 fullLiftPR (at1 aa.out.pr x) (at1 s.out.pr x) (at1 kk.out.pr x) := by
  change eval (three fullLiftPR aa.out.pr s.out.pr kk.out.pr) (push x Fin.elim0) = _
  rw [StockModelCutHeader.threeE] <;> rfl

theorem modelIndRawSubst (aa : Rep u a) (s : Rep u (fun _ => SortTy.nat))
    {k : X → Nat} (kk : Rep u k) {w : X → Tm} (ww : Rep u w) (x : M) :
    at1 (aa.Fm_subst s kk ww).out.pr x =
      eval fullSubPR (input4 (at1 aa.out.pr x) (at1 s.out.pr x)
        (at1 kk.out.pr x) (at1 ww.out.pr x)) := by
  change eval (StockIndexedSourcePRInferTheory.four fullSubPR
    aa.out.pr s.out.pr kk.out.pr ww.out.pr) (push x Fin.elim0) = _
  rw [four_actual] <;> rfl

theorem modelIndRawZero (aa : Rep u a) (x : M) :
    at1 (aa.Fm_subst Rep.sortNat (Rep.K 0) baseTerm).out.pr x =
      eval fullSubPR (input4 (at1 aa.out.pr x) Z Z zeroTermWord) := by
  rw [modelIndRawSubst,modelIndSort,Rep_K_M,lit_zero,modelIndTermZero]

theorem modelIndRawSucc (aa : Rep u a) (x : M) :
    at1 aa.Fm_substSucc.out.pr x =
      eval fullSubPR (input4 (at3 fullLiftPR (at1 aa.out.pr x) Z O) Z Z succSlotTermWord) := by
  rw [succCircuit,modelIndRawSubst,modelIndRawLift]
  simp only [modelIndSort,Rep_K_M,lit_zero,modelIndTermSucc] <;> rfl

#print axioms modelIndRawZero
#print axioms modelIndRawSucc
end StockSponsor.PRA.Delayed.IndIngress
