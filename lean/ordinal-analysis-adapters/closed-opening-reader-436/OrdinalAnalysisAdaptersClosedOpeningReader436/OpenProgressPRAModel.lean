import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressPRADefinable
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open PRSource Aperture.Bridge UniformHenkin
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressPRAModel : Aperture.PRA.Ops M := modelOps parity s

def eqTermDef (f g : M→M)
    (df : graphDef parity s (fun xs : Fin 1→M=>f (xs 0)))
    (dg : graphDef parity s (fun xs : Fin 1→M=>g (xs 0))) :
    s.Definable ES HE (fun xs : Fin 1→M=>f (xs 0)=g (xs 0)) := by
  let rf : Fin 2→Fin 3 := Fin.cases 0 (fun _=>2)
  let rg : Fin 2→Fin 3 := Fin.cases 1 (fun _=>2)
  let re : Fin 2→Fin 3 := Fin.cases 0 (fun _=>1)
  let Q (xs : Fin 3→M) := (xs 0=f (xs 2) ∧ xs 1=g (xs 2)) ∧ xs 0=xs 1
  have D : s.Definable ES HE Q := ((df.reindex rf).conj (dg.reindex rg)).conj ((eqDef parity s).reindex re)
  apply (Seed.Definable.hideFirst (s:=s) (eq:=ES) (hEq:=HE) (n:=1) 2 D).congr
  intro xs
  constructor
  · rintro ⟨ys,h⟩
    change (Seed.prefixVec ys xs 0=f (Seed.prefixVec ys xs 2) ∧
      Seed.prefixVec ys xs 1=g (Seed.prefixVec ys xs 2)) ∧
      Seed.prefixVec ys xs 0=Seed.prefixVec ys xs 1 at h
    have h0 : Seed.prefixVec ys xs 0=ys 0 := Seed.prefixVecLeft ys xs 0
    have h1 : Seed.prefixVec ys xs 1=ys 1 := Seed.prefixVecLeft ys xs 1
    have h2 : Seed.prefixVec ys xs 2=xs 0 := Seed.prefixVecRight ys xs 0
    rw [h0,h1,h2] at h
    exact h.1.1.symm.trans (h.2.trans h.1.2)
  · intro h
    let ys : Fin 2→M := Fin.cases (f (xs 0)) (fun _=>g (xs 0))
    refine ⟨ys,?_⟩
    unfold Q
    have h0 : Seed.prefixVec ys xs 0=ys 0 := Seed.prefixVecLeft ys xs 0
    have h1 : Seed.prefixVec ys xs 1=ys 1 := Seed.prefixVecLeft ys xs 1
    have h2 : Seed.prefixVec ys xs 2=xs 0 := Seed.prefixVecRight ys xs 0
    rw [h0,h1,h2]
    exact ⟨⟨rfl,rfl⟩,h⟩

theorem qfDef {q : M→Prop} (h : Aperture.PRA.QF q) :
    Nonempty (s.Definable ES HE (fun xs : Fin 1→M=>q (xs 0))) := by
  induction h with
  | eq ha hb => exact ⟨eqTermDef parity s _ _
      (Classical.choice (termDef parity s ha)) (Classical.choice (termDef parity s hb))⟩
  | bot => exact ⟨Seed.Definable.bottom 1⟩
  | imp hp hq ip iq =>
    refine ⟨((Classical.choice ip).neg.disj (Classical.choice iq)).congr ?_⟩
    intro xs
    tauto
  | conj hp hq ip iq => exact ⟨(Classical.choice ip).conj (Classical.choice iq)⟩
  | disj hp hq ip iq => exact ⟨(Classical.choice ip).disj (Classical.choice iq)⟩

theorem modelInduction (q : M→Prop) (d : Aperture.PRA.QF q)
    (base : q (Aperture.PRA.Z : M)) (step : ∀ x,q x→q (Aperture.PRA.S x)) :
    ∀ x,q x := by
  obtain ⟨D⟩ := qfDef parity s d
  have h0 : (Aperture.PRA.Z : M)=s.zero ES HE := by
    exact modelZero parity s Fin.elim0
  have hs (x : M) : Aperture.PRA.S x=s.successor ES HE x := by
    exact modelSucc parity s (Aperture.PRA.push x Fin.elim0)
  have de (x : M) : s.Eval ES HE D.formula (Seed.bindEnv x D.params)↔q x := by
    have e : Seed.bindEnv x D.params=s.envPrefix ES HE (fun _ : Fin 1=>x) D.params := by
      funext i
      cases i with
      | zero=>rfl
      | succ n=>
        change D.params n=_
        simpa [Nat.add_comm] using (s.envPrefixParam ES HE (fun _ : Fin 1=>x) D.params n).symm
    rw [e]
    exact D.exact _
  intro x
  apply (de x).mp
  apply s.evalInduction ES HE D.formula D.params
  · apply (de _).mpr
    exact h0 ▸ base
  · intro y hy
    apply (de _).mpr
    exact hs y ▸ step y ((de y).mp hy)

theorem modelPRA : Aperture.PRA.Model M where
  toEquations := modelEquations parity s
  induction := modelInduction parity s

#print axioms qfDef
#print axioms modelPRA
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
