import ArchivePAFirstOrder
import FirstNormalizedOpen

/-! Actual raw first-order graph-profile admission and output of the
original selected arithmetic compiler. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace Subclock.FiniteType.Extract.PAFirstOrder
open Subclock.Deduction Subclock.Deduction.Aca
open Subclock.Deduction.Aca.Model
open Aperture.Bridge (PR)
open ArithmeticCalculusL2
open ArithmeticCalculusL2.Scoped (F)
open Z3Source (Pf infer)
def rawSentence (p:PR 2):Z3Source.Seq:=
  ⟨(ant p).map (fun f=>f.val.raw),[(goal p).val.raw]⟩

theorem actualRawFirstOnly (p:PR 2)(d:Deriv arithmeticLeaves [] (WOSource.sentence p)):
    ∃ pf:Pf, FirstOnly pf ∧ infer [0,2] pf=some (rawSentence p) := by
  let G:= (ant p).map modern0
  let a:=modern0 (goal p)
  have hG:∀ f∈G,f.flat:=by
    intro f hf
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hf
    exact modern0Flat b (antFlat p b hb)
  have ha:a.flat:=modern0Flat (goal p) (goalFlat p)
  have hΓ:∀ f∈namedAnt p,L2Logic.L2.IsArith f:=by
    intro f hf
    rw [namedAntMap] at hf
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hf
    exact print0Arith b (antFlat p b hb)
  have hp:L2Logic.L2.IsArith (namedGoal p):=print0Arith _ (goalFlat p)
  let ρ:Nat→ArithmeticCalculusL2.Scoped.N 0:=fun _=>.zero
  have hmap:(namedAnt p).map (Named.formula ρ twoNames)=G.map F.normalize:=by
    rw [namedAntMap,List.map_map,List.map_map]
    apply List.map_congr_left
    intro f hf
    exact print0Parity f (antFlat p f hf)
  have ht:Named.formula ρ twoNames (namedGoal p)=a.normalize:=print0Parity _ (goalFlat p)
  obtain ⟨q⟩:=Named.firstNormalizedOpenDerives (namedAnt p) (namedGoal p) G a
    (actualNamedProof p d) hΓ hp ρ twoNames hmap ht hG ha
  refine ⟨q.val.proof,q.property,?_⟩
  have e:=q.val.checked
  have hG' : G.map ArithmeticCalculusL2.Scoped.F.raw=(rawSentence p).ant:=by
    unfold G
    simp only [List.map_map,Function.comp_def,modern0Raw]
    rfl
  have ha': [a.raw]=(rawSentence p).suc:=by
    unfold a
    rw [modern0Raw]
    rfl
  have hs:Z3Source.Seq.mk (G.map ArithmeticCalculusL2.Scoped.F.raw) [a.raw]=rawSentence p:=by
    rw [hG',ha']
  exact e.trans (congrArg some hs)


#print axioms actualRawFirstOnly
end Subclock.FiniteType.Extract.PAFirstOrder
