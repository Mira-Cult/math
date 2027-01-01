import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralRowProgress
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context LogicCommon.Hilbert
open _root_.ParameterFreeReaders.Buchholz.ID.ND (relationOperator)

def singletonTerm (x : PATerm) : Fin 1→PATerm := fun _=>x

theorem edgeEnvValues {n : Nat} (ts : Fin n→PATerm) (v : PATerm) (k : Nat) (hk : k<2) :
    termAt (Fin.cases v ts) k=termAt (Fin.cases v (singletonTerm (termAt ts 0))) k := by
  have e:k=0∨k=1:=by omega
  rcases e with rfl|rfl
  · rfl
  · rw [termAtConsSucc,termAtConsSucc]
    rfl

theorem relationOperatorReadback {T : L2Form→Prop} (p : PR 2) (op : PR 3)
    (R : Formula) (hR : ∀ k∈R.free,k<2) (j : Nat) {n : Nat} (ts : Fin n→PATerm) :
    FormEquiv T (litFormula p op ts (relationOperator j R))
      ((edgePredRel p op R j).compile (singletonTerm (termAt ts 0))) := by
  apply FormEquiv.allRel _ _ ts (singletonTerm (termAt ts 0))
  intro y
  have h := (nnfNeg (T:=T) p op R (n+1) (Fin.cases y ts)).neg.trans (FormEquiv.doubleNeg _)
  have h' := h.trans (nnfEnvCongr p op R (Fin.cases y ts) (Fin.cases y (singletonTerm (termAt ts 0)))
    (fun k hk=>edgeEnvValues ts y k (hR k hk)))
  have hr := (rowReadbackEquiv (T:=T) p op (Fin.cases y ts) j (.var 0)).trans
    (projMemEquiv (Fin.cases y (singletonTerm (termAt ts 0))) j 0).symm
  exact h'.imp hr

theorem relationOperatorReplaceRef (R : Formula) (i j : Nat) (hR : R.lower i) :
    (relationOperator i R).replace i (rowRef j)=relationOperator j R := by
  simp only [relationOperator,Formula.replace,ite_true]
  rw [Formula.replaceLower _ _ _ ((Formula.lower_neg _ _).mpr hR)]
  rfl

/-- Closure for the exact earlier-parameter predecessor relation,
including arbitrary arithmetical alias-table edges. -/
theorem relationRowClosure {T : L2Form→Prop} (p : PR 2) (op : PR 3) (i : Nat) (R : Formula)
    (hR : R.lower i) (scope : ∀ k∈R.free,k<2)
    (Γ : List L2Form) (hRow : Deriv T Γ (L2Logic.Pi11CA0.Accessibility.rowSpec (runtimeRowData p op i R hR)))
    {n : Nat} (ts : Fin n→PATerm) (t : NTerm)
    (d : Deriv T Γ (litFormula p op ts ((relationOperator i R).at t))) :
    Deriv T Γ (litFormula p op ts (.row i t true)) := by
  let D:=runtimeRowData p op i R hR
  have hProg : Deriv T Γ (L2Logic.Pi11CA0.Accessibility.prog D i):=
    mp ((under T Γ).and_left _ _) hRow
  have progress := (rowProgressEquiv p op i R hR i).mp hProg
  have ht := (nnfAt (T:=T) p op (relationOperator i R) ts t).mpr d
  have pred := (relationOperatorReadback p op R scope i (Fin.cases (ntermAt ts t) ts)).mp ht
  have hd:=Relation.allCompileElim (.imp (edgePredRel p op R i) (.mem i (.proj 0))) Fin.elim0
    (ntermAt ts t) progress
  have ee : (Fin.cases (ntermAt ts t) Fin.elim0 : Fin 1→PATerm)=singletonTerm (ntermAt ts t) := by
    funext k
    exact Fin.cases rfl (fun j=>Fin.elim0 j) k
  rw [ee] at hd
  have dMem := (projMemEquiv (singletonTerm (ntermAt ts t)) i 0).mp
    (mp hd pred)
  exact (rowReadbackEquiv p op ts i t).mpr dMem

#print axioms relationOperatorReadback
#print axioms relationRowClosure
end ParameterFreeReaders.Buchholz.ID.Candidates
