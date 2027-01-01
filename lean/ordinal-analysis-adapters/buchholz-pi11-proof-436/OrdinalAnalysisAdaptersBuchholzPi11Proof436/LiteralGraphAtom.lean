import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralArithmeticRoster
import PRALogic.ModelAutomation.PackedArithmetic
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code
open Aperture.PRA.Object (Tm Fm)
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context LogicCommon.Hilbert
open Aperture.Batch Aperture.Graded.PrimitiveDescent.Index
open _root_.ParameterFreeReaders.Buchholz.ID.PRSource (graphSymbol graphAtom)

namespace Source
open Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable

theorem eqBitModel {n : Nat} (f g : PR n) {M : Type} [Ops M] [Model M] (xs : Fin n→M) :
    eval (eqBit f g) xs=Aperture.PRA.O ↔ eval f xs=eval g xs := by
  unfold eqBit
  rw [eqIfE',constE,Equations.zero]
  by_cases h:eval f xs=eval g xs
  · simp [h];rfl
  · simp [h,show (Aperture.PRA.Z:M)≠Aperture.PRA.O from fun e=>Equations.nz Aperture.PRA.Z e.symm]

theorem eqBitForward {n : Nat} (f g : PR n) :
    Aperture.PRA.Object.Derives Aperture.PRA.Object.plain [] (.imp (predicateFormula (eqBit f g)) (programEquality f g)) := by
  apply Aperture.PRA.Object.complete
  intro M _ _ _ ν _ h
  have e : eval (eqBit f g) (fun i=>ν i.val)=Aperture.PRA.O:=by
    simpa [predicateFormula,Fm.holds,programTm,Tm.val,Tm.valSucc,Tm.valZero,Aperture.PRA.O] using h
  have he:=(eqBitModel f g _).mp e
  simpa [programEquality,Fm.holds,programTm,Tm.val] using he

theorem eqBitBackward {n : Nat} (f g : PR n) :
    Aperture.PRA.Object.Derives Aperture.PRA.Object.plain [] (.imp (programEquality f g) (predicateFormula (eqBit f g))) := by
  apply Aperture.PRA.Object.complete
  intro M _ _ _ ν _ h
  have e : eval f (fun i=>ν i.val)=eval g (fun i=>ν i.val):=by
    simpa [programEquality,Fm.holds,programTm,Tm.val] using h
  have he:=(eqBitModel f g _).mpr e
  simpa [predicateFormula,Fm.holds,programTm,Tm.val,Tm.valSucc,Tm.valZero,Aperture.PRA.O] using he
end Source

variable {T : L2Form→Prop} {Γ : List L2Form}
theorem eqBitGraphRead {n : Nat} (f g : PR n) (ts : Fin n→PATerm) (a b : PATerm)
    (hf : Deriv T Γ (graph f ts a)) (hg : Deriv T Γ (graph g ts b)) :
    Deriv T Γ (graph (eqBit f g) ts (.num 1)) ↔ Deriv T Γ (.eq a b) := by
  let ρ:=envTerms ts
  have fQ:=programTmGraph f ts a hf
  have gQ:=programTmGraph g ts b hg
  constructor
  · intro d
    have imp := praLiteralTransfer (T:=T) (Source.eqBitForward f g) ρ
    have eq := mp (lift imp) ((predicateRead (eqBit f g) ts).mpr d)
    exact eqElim (programTm f) (programTm g) ρ a b eq fQ gQ
  · intro d
    have eq := eqIntro (programTm f) (programTm g) ρ a b fQ gQ d
    have imp := praLiteralTransfer (T:=T) (Source.eqBitBackward f g) ρ
    exact (predicateRead (eqBit f g) ts).mp (mp (lift imp) eq)

theorem graphSymbolPR {n : Nat} (history : PR 2) (op : PR 3) (f : PR n) :
    runtimePredicatePR history op (graphSymbol f) (n+1)=eqBit (.proj 0) (.comp f (fun i=>.proj i.succ)) := by
  have h:graphSymbol f /2-1=encode n (serialFast f):=by unfold graphSymbol;omega
  have ne : ¬(graphSymbol f=0∨graphSymbol f%2=1):=by unfold graphSymbol;omega
  simp [runtimePredicatePR,ne,graphPredicatePR,h,decoded,serialFast_eq,decode_serial]

theorem graphSymbolRead {n : Nat} (history : PR 2) (op : PR 3) (f : PR n)
    (ts : Fin n→PATerm) (v : PATerm) :
    Deriv T Γ (graph (runtimePredicatePR history op (graphSymbol f) (n+1)) (Fin.cases v ts) (.num 1)) ↔
      Deriv T Γ (graph f ts v) := by
  rw [graphSymbolPR]
  let us : Fin (n+1)→PATerm:=Fin.cases v ts
  let g : PR (n+1):=.comp f (fun i=>.proj i.succ)
  have comp (Δ : List L2Form) (w : PATerm) : Deriv T Δ (graph g us w) ↔ Deriv T Δ (graph f ts w) :=
    graphCompValues _ _ us ts w (fun _=>eqRefl _)
  constructor
  · intro d
    apply withGraphValue f ts _ []
    intro y _ h
    let Δ:=Γ++[graph f ts (.var y)]
    have ext : ∀ a∈Γ,a∈Δ:=fun _ ha=>List.mem_append_left _ ha
    have hg:=(comp Δ (.var y)).mpr h
    have eq := (eqBitGraphRead (.proj 0) g us v (.var y) (eqRefl _) hg).mp (weaken d ext)
    exact graphEqOutput f ts (eqSymm eq) h
  · intro d
    have hg := (comp Γ v).mpr d
    exact (eqBitGraphRead (.proj 0) g us v v (eqRefl _) hg).mpr (eqRefl _)

#print axioms eqBitGraphRead
#print axioms graphSymbolRead
end ParameterFreeReaders.Buchholz.ID.Candidates
