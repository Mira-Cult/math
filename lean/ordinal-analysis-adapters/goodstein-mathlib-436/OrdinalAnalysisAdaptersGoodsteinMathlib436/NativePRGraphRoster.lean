import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinL2Transfer

/-! Actual arithmetic-comprehension graph realization for a literal
binary PR program with its first input retained as a parameter. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.Object
open Aperture Bridge Code PRA.Packed PRA.Packed.Rows
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable

def fiberTest (f:PR 2):PR 2 :=
  eqIf (two f (.proj 1) (one first (.proj 0))) (one second (.proj 0)) (constant 1) .zero

theorem fiberTestModel {M:Type}[Ops M][PRA.Model M](f:PR 2)(i u n:M):
    at2 (fiberTest f) (pairN i u) n=O ↔ at2 f n i=u:=by
  unfold at2 fiberTest
  rw [eqIfE',twoE,oneE,oneE,Equations.proj,Equations.proj,constE,Equations.zero]
  change (if at2 f n (F (pairN i u))=G (pairN i u) then O else Z)=O ↔ at2 f n i=u
  rw [fstPair,sndPair]
  by_cases h:at2 f n i=u
  · simp [h]
  · simp [h,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]

def pairProgram : PR 2 := pair (.proj 0) (.proj 1)

def fiberPairMatrix (f:PR 2) : Fm :=
  .imp (.eq (Tm.two pairProgram (.var 0) (.var 1)) (.var 2))
    (.imp (.eq (Tm.two f (.var 3) (.var 0)) (.var 1))
       (.eq (Tm.two (fiberTest f) (.var 2) (.var 3)) (.succ .zero)))
def fiberReadMatrix (f:PR 2) : Fm :=
  .imp (.eq (Tm.two pairProgram (.var 0) (.var 1)) (.var 2))
    (.imp (.eq (Tm.two (fiberTest f) (.var 2) (.var 3)) (.succ .zero))
       (.eq (Tm.two f (.var 3) (.var 0)) (.var 1)))

theorem fiberPairDerives (f:PR 2):Derives plain [] (fiberPairMatrix f):=by
  apply complete
  intro M _ _ _ ν _
  simp only [fiberPairMatrix,Fm.holds,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  intro a b
  rw [←a]
  change at2 (fiberTest f) (at2 pairProgram (ν 0) (ν 1)) (ν 3)=O
  have e:at2 pairProgram (ν 0) (ν 1)=pairN (ν 0) (ν 1):=by unfold at2 pairProgram;rw [pairE,Equations.proj,Equations.proj];rfl
  rw [e];exact (fiberTestModel f _ _ _).mpr b

theorem fiberReadDerives (f:PR 2):Derives plain [] (fiberReadMatrix f):=by
  apply complete
  intro M _ _ _ ν _
  simp only [fiberReadMatrix,Fm.holds,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  intro a b
  rw [←a] at b
  have e:at2 pairProgram (ν 0) (ν 1)=pairN (ν 0) (ν 1):=by unfold at2 pairProgram;rw [pairE,Equations.proj,Equations.proj];rfl
  rw [e] at b
  exact (fiberTestModel f _ _ _).mp b

end Aperture.PRA.Object
namespace L2Logic.ACA0.Context
open L2Logic.CodedOmega L2Logic.L2 L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PALogic.Spec.PA PALogic.PRRepresentation PALogic.PAControls
open Aperture.Bridge Aperture.Code
open Aperture.PRA.Object (Tm Fm pairProgram fiberTest fiberPairMatrix fiberReadMatrix fiberPairDerives fiberReadDerives)
open OrdinalProperties.Goodstein.Coded (twoEqRead v2)
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem fiberPairGraph (f:PR 2)(ρ:Nat→Term)
    (p:D T Γ (graph pairProgram (v2 (ρ 0) (ρ 1)) (ρ 2))):
    D T Γ (graph f (v2 (ρ 3) (ρ 0)) (ρ 1)) ↔ D T Γ (graph (fiberTest f) (v2 (ρ 2) (ρ 3)) (.num 1)):=by
  have v (i:Nat):D T Γ (termGraph (.var i) ρ (ρ i)):=(termVar i ρ _ Γ).mpr (eqRefl _)
  have o:D T Γ (termGraph (.succ .zero) ρ (.num 1)):=termSuccGraph ρ .zero .zero (termZeroGraph _)
  let a:=twoEqRead (T:=T) (Γ:=Γ) pairProgram (.var 0) (.var 1) (.var 2) ρ _ _ _ (v 0) (v 1) (v 2)
  let b:=twoEqRead (T:=T) (Γ:=Γ) f (.var 3) (.var 0) (.var 1) ρ _ _ _ (v 3) (v 0) (v 1)
  let c:=twoEqRead (T:=T) (Γ:=Γ) (fiberTest f) (.var 2) (.var 3) (.succ .zero) ρ _ _ _ (v 2) (v 3) o
  constructor
  · intro d
    have h: D T [] (translate ρ (fiberPairMatrix f)):=praLiteralTransfer (T:=T) (fiberPairDerives f) ρ
    exact c.mp (mp (mp (weaken h (by simp)) (a.mpr p)) (b.mpr d))
  · intro d
    have h: D T [] (translate ρ (fiberReadMatrix f)):=praLiteralTransfer (T:=T) (fiberReadDerives f) ρ
    exact b.mp (mp (mp (weaken h (by simp)) (a.mpr p)) (c.mpr d))

def fiberSpec (f:PR 2)(n:Term)(X x:Nat):L2.Form :=
  .all0 x (.iff (.mem (.var x) X) (graph (fiberTest f) (v2 (.var x) n) (.num 1)))

theorem fiberSpecDerives (f:PR 2)(n:Term)(X x:Nat):
    D T Γ (.ex1 X (fiberSpec f n X x)):=by
  apply lift
  exact .ax (.arithComp x X (graph (fiberTest f) (v2 (.var x) n) (.num 1))
    (L2Logic.CodedOmega.Arithmetic.ofPA_arith _)
    (by unfold graph;rw [L2Logic.ofPA_freeSetVars_nil];simp))

#print axioms fiberPairGraph
#print axioms fiberSpecDerives
end L2Logic.ACA0.Context
