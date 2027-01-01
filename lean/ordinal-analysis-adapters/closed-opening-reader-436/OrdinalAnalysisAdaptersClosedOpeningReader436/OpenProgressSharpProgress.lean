import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSharpBase
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressNativeRows
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressCompleteSource
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressPackedEnv
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressNativeAtoms
import ParameterFreeReadersCoding.PRGraphEquations
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 120000
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open Aperture.Bridge Aperture.Code Aperture.PRA UniformHenkin PRSource
open Aperture.PRA.Packed
noncomputable section

variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (pTop pUnder : PR 2)
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressSharpProgress : Ops M := modelOps parity s
local instance instModelOpenProgressSharpProgress : Model M := modelPRA parity s

local notation "ep" => (fun x : M => s.arithRel ES HE 1 [x])
local notation "er" => (fun x y : M => s.arithRel ES HE 0 [x,y])

theorem modelProgress
    (read : ∀ x y : M,s.arithRel ES HE 0 [x,y] ↔ at2 pTop x y=Aperture.PRA.O)
    (topZ : ∀ y : M,at2 pTop (Z : M) y=(Z : M))
    (topS : ∀ x y : M,at2 pTop (S x) (S y)=at2 pUnder x y)
    (minimum : (∃ a : M,¬ep (S a)) →
      ∃ a : M,¬ep (S a) ∧
        ∀ b : M,¬ep (S b)→at2 pUnder b a≠Aperture.PRA.O) :
    s.Eval ES HE (OpenProgress.E 0 1) (fun i=>s.mkTerm ES HE (.var i)) ∨
      s.Eval ES HE (OpenProgress.P 1 (.num 0) true) (fun i=>s.mkTerm ES HE (.var i)) := by
  classical
  have hp0 : s.Eval ES HE (OpenProgress.P 1 (.num 0) true) (fun i=>s.mkTerm ES HE (.var i)) ↔
      ep Z := by
    unfold OpenProgress.P
    rw [s.evalArith]
    simp only [List.map_cons,List.map_nil,s.termValueNum]
    change s.arithRel ES HE 1 [s.mkTerm ES HE (.num 0)] ↔ s.arithRel ES HE 1 [modelEval parity s (.zero : PR 0) Fin.elim0]
    rw [modelZero parity s Fin.elim0]
    rfl
  by_cases hp : ep Z
  · exact Or.inr (hp0.mpr hp)
  · left
    have hex : ∃ x : M,¬ep x ∧ ∀ y : M,er y x→ep y := by
      by_cases occ : ∃ a : M,¬ep (S a)
      · obtain ⟨a,ha,hmin⟩:=minimum occ
        refine ⟨S a,ha,?_⟩
        intro y h
        rcases casesZS y with rfl|⟨b,rfl⟩
        · have he := (read Z (S a)).mp h
          rw [topZ] at he
          exact False.elim ((Equations.nz (Z : M)) he.symm)
        · by_contra hn
          have he := (read (S b) (S a)).mp h
          rw [topS] at he
          exact hmin b hn he
      · refine ⟨Z,hp,?_⟩
        intro y h
        rcases casesZS y with rfl|⟨b,rfl⟩
        · have he := (read Z Z).mp h
          rw [topZ] at he
          exact False.elim ((Equations.nz (Z : M)) he.symm)
        · by_contra hn
          exact occ ⟨b,hn⟩
    obtain ⟨x,hx,hmin⟩:=hex
    unfold OpenProgress.E OpenProgress.Ebody OpenProgress.P
    rw [s.evalEx]
    refine ⟨x,?_⟩
    rw [s.evalConj,s.evalArithNeg,s.evalAll]
    simp only [List.map_cons,List.map_nil,s.termValueVar,Seed.bindEnv]
    refine ⟨hx,?_⟩
    intro y
    rw [s.evalDisj,s.evalArithNeg,s.evalArith]
    simp only [List.map_cons,List.map_nil,s.termValueVar,Seed.bindEnv]
    exact Classical.em (er y x) |>.elim (fun h=>Or.inr (hmin y h)) Or.inl

#print axioms modelProgress
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
