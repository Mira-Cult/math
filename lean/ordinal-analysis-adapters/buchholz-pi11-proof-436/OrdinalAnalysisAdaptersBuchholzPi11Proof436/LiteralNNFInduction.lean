import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralNNFSequent
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context LogicCommon.Hilbert

theorem nnfIndNext {T : L2Form→Prop} (p : PR 2) (op : PR 3) (F : Formula)
    {n : Nat} (ts : Fin n→PATerm) (v : PATerm) :
    FormEquiv T (litFormula p op (Fin.cases (.succ v) ts) F)
      (litFormula p op (Fin.cases v ts) (F.shiftParams.at (.succ (.var 0)))) := by
  have sh:=nnfRename (T:=T) p op F (Fin.cases (.succ v) ts)
    (Fin.cases (.succ v) (Fin.cases v ts)) (renLift Nat.succ) (by
      intro i
      cases i with
      | zero=>rfl
      | succ j=>simp [renLift,termAtConsSucc])
  have ha:=nnfAt (T:=T) p op F.shiftParams (Fin.cases v ts) (.succ (.var 0))
  exact sh.trans ha

theorem literalInduction {T : L2Form→Prop} (p : PR 2) (op : PR 3) (F : Formula) (t : NTerm) :
    LiteralSequent T p op [(F.at (.num 0)).neg,F.inductionFailure,F.at t] := by
  intro n ts Γ h
  let R:=nnfRelation p op F (n+1)
  have b0 : Deriv T Γ (litFormula p op ts (F.at (.num 0))) :=
    (FormEquiv.doubleNeg _).mp ((nnfNeg (T:=T) p op (F.at (.num 0)) n ts).neg.mp (h _ (by simp)))
  have base : Deriv T Γ (R.compile (Fin.cases .zero ts)) :=
    (nnfAt (T:=T) p op F ts (.num 0)).mpr b0
  let Fail:=(F.conj (F.shiftParams.at (.succ (.var 0))).neg)
  have noFail : Deriv T Γ ((Relation.all (.neg (nnfRelation p op Fail (n+1)))).compile ts) :=
    (FormEquiv.doubleNeg _).mp (h F.inductionFailure (by simp))
  have all : Deriv T Γ ((Relation.all R).compile ts) := by
    apply Relation.compileInduction R ts base
    intro x _ _
    let A:=R.compile (Fin.cases (.var x) ts)
    let B:=R.compile (Fin.cases (.succ (.var x)) ts)
    let Δ:=Γ++[A]
    apply fromFalse
    let Ψ:=Δ++[.neg B]
    have ext : ∀ f∈Γ,f∈Ψ:=fun f hf=>List.mem_append_left _ (List.mem_append_left _ hf)
    have a : Deriv T Ψ A:=hyp (by simp [Ψ,Δ])
    have nb : Deriv T Ψ (.neg B):=hyp (by simp [Ψ])
    have nb' := (nnfIndNext (T:=T) p op F ts (.var x)).neg.mp nb
    have b' := (nnfNeg (T:=T) p op (F.shiftParams.at (.succ (.var 0))) (n+1) (Fin.cases (.var x) ts)).mpr nb'
    have failure : Deriv T Ψ (litFormula p op (Fin.cases (.var x) ts) Fail) :=
       (under T Ψ).and_intro a b'
    have nf:=Relation.allCompileElim (.neg (nnfRelation p op Fail (n+1))) ts (.var x) (weaken noFail ext)
    exact literalBot failure nf
  have result := (nnfAt (T:=T) p op F ts t).mp (Relation.allCompileElim R ts (ntermAt ts t) all)
  exact literalBot result (h (F.at t) (by simp))

#print axioms literalInduction
end ParameterFreeReaders.Buchholz.ID.Candidates
