import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressGraphEquations
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open PRSource Aperture.Bridge UniformHenkin
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol

theorem modelNz (x : M) : s.successor ES HE x≠s.zero ES HE := by
  let ρ : Nat→M := fun _=>x
  have d : ParametricProof B (thresholdTruth R base 1)
      [.arith ES [(.var 0 : NTerm).succ,.num 0] false] := by
    apply ParametricProof.arithmetic
    intro v env
    change thresholdTruth R base 1 v ES [(NTerm.var 0).succ.eval env,0]=false
    cases e : thresholdTruth R base 1 v ES [(NTerm.var 0).succ.eval env,0] with
    | false => rfl
    | true =>
      have h := (HE v _ _).mp e
      rw [NTerm.succ,NTerm.eval_add] at h
      omega
  have h := s.evalProof ES HE _ (UniformInitial.ofParametric s.valuation d) ρ
  rw [s.evalArithNeg] at h
  simp only [List.map_cons,List.map_nil,s.termValueSucc,s.termValueVar,s.termValueNum,s.arithEq] at h
  exact h

theorem modelInj (x y : M) (hxy : s.successor ES HE x=s.successor ES HE y) : x=y := by
  let ρ : Nat→M := fun i=>if i=0 then x else y
  have d : ParametricProof B (thresholdTruth R base 1)
      [.arith ES [.var 0,.var 1] true,.arith ES [(.var 0 : NTerm).succ,(.var 1 : NTerm).succ] false] := by
    apply ParametricProof.arithmeticClause
    · intro a ha
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha
      rcases ha with rfl|rfl <;> trivial
    · intro v env
      by_cases h : env 0=env 1
      · exact ⟨ES,[.var 0,.var 1],true,by simp,(HE v _ _).mpr h⟩
      · refine ⟨ES,[(.var 0 : NTerm).succ,(.var 1 : NTerm).succ],false,by simp,?_⟩
        change thresholdTruth R base 1 v ES [(NTerm.var 0).succ.eval env,(NTerm.var 1).succ.eval env]=false
        cases e : thresholdTruth R base 1 v ES [(NTerm.var 0).succ.eval env,(NTerm.var 1).succ.eval env] with
        | false => rfl
        | true =>
          have g := (HE v _ _).mp e
          rw [NTerm.succ,NTerm.succ,NTerm.eval_add,NTerm.eval_add] at g
          change env 0+1=env 1+1 at g
          exact False.elim (h (by omega))
  obtain ⟨p,hp,h⟩ := s.evalSequent ES HE _ (UniformInitial.ofParametric s.valuation d) ρ
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with e|e
  · subst p
    rw [s.evalArith] at h
    simpa [s.termValueVar,s.arithEq,ρ] using h
  · subst p
    rw [s.evalArithNeg] at h
    exact False.elim (h (by simpa [s.termValueSucc,s.termValueVar,s.arithEq,ρ] using hxy))

local instance instOpsOpenProgressPRAEquations : Aperture.PRA.Ops M := modelOps parity s

theorem modelEquations : Aperture.PRA.Equations M where
  nz x := by
    change modelEval parity s .succ (Aperture.PRA.push x Fin.elim0)≠modelEval parity s (.zero : PR 0) Fin.elim0
    rw [modelSucc,modelZero]
    exact modelNz parity s x
  inj x y h := by
    change modelEval parity s .succ (Aperture.PRA.push x Fin.elim0)=
      modelEval parity s .succ (Aperture.PRA.push y Fin.elim0) at h
    rw [modelSucc,modelSucc] at h
    exact modelInj parity s x y h
  zero a := by
    change modelEval parity s .zero a=modelEval parity s (.zero : PR 0) Fin.elim0
    rw [modelZero,modelZero]
  proj i a := modelProj parity s i a
  comp f g a := modelComp parity s f g a
  recZ b r a := by
    change modelEval parity s (.recN b r)
      (Aperture.PRA.push (modelEval parity s (.zero : PR 0) Fin.elim0) a)=modelEval parity s b a
    rw [modelZero]
    exact modelRecZero parity s b r a
  recS b r x a := by
    change modelEval parity s (.recN b r)
      (Aperture.PRA.push (modelEval parity s .succ (Aperture.PRA.push x Fin.elim0)) a)=
       modelEval parity s r (Aperture.PRA.push (modelEval parity s (.recN b r) (Aperture.PRA.push x a))
         (Aperture.PRA.push x a))
    rw [modelSucc]
    exact modelRecSucc parity s b r a x

#print axioms modelEquations
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
