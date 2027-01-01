import OpenAggregateAlphabet
import OrdinalAnalysisAdaptersAggregate436.OpenAggregateLower
import AggregateCalibration
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option linter.style.haveILetI false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis OrderFormation
open NativeLongAsk.OrderSemantic.AggregateCalibration
open OrdinalAnalysis.OrdinaryBH.TraceIndexed
open Aperture.Levels Ordinal NativeLongAsk.HistoricalQuietGraph
noncomputable section

def stagePrefix (g b k : Nat) :
    RelationalEmbedding ((stageFunctor.{0} g b).obj (RelationalOrder.finite k))
      ((prefixFunctor.{0} g b).obj (RelationalOrder.finite k)) where
  embed x:=⟨⟨true⟩,⟨⟨⟨b,Nat.lt_succ_self _⟩⟩,⟨⟨false⟩,x⟩⟩⟩
  injective := by intro x y h; cases h; rfl
  exact := by
    intro x y
    constructor
    · intro h
      cases h with
      | left _ _ h=>exact False.elim (RelationalOrder.two.irrefl _ h)
      | right _ h=>
        cases h with
        | left _ _ h=>exact False.elim (Nat.lt_irrefl _ h)
        | right _ h=>
          cases h with
          | left _ _ h=>exact False.elim (RelationalOrder.two.irrefl _ h)
          | right _ h=>exact h
    · exact fun h=>.right _ (.right _ (.right _ h))

def liftPrefix (g n k : Nat) :
    StrictEmbedding ((prefixFunctor.{0} g n).obj (RelationalOrder.finite k)).lt
      ((prefixFunctor.{1} g n).obj (RelationalOrder.finite k)).lt where
  embed x:=Classical.choose (prefixNameComplete.{1} g n k _ (prefixNameValid.{0} g n k x))
  injective := by
    intro x y h
    apply prefixNameInjective
    exact (Classical.choose_spec (prefixNameComplete.{1} g n k _ (prefixNameValid.{0} g n k x))).symm.trans
      ((congrArg (prefixName.{1} g n k) h).trans
        (Classical.choose_spec (prefixNameComplete.{1} g n k _ (prefixNameValid.{0} g n k y))))
  exact := by
    intro x y
    rw [←prefixNameExact,←prefixNameExact]
    rw [Classical.choose_spec (prefixNameComplete.{1} g n k _ (prefixNameValid.{0} g n k x)),
      Classical.choose_spec (prefixNameComplete.{1} g n k _ (prefixNameValid.{0} g n k y))]

/-- Each closed stage maps into literal zero-arity ordinary collapsing
terms of a finite open aggregate cutoff. -/
theorem closedStageIntoOrdinary {g b : Nat} {p : SemanticPotential g root}
    (h : (semanticAlgebra g).synth b b root=some p) :
    ∃ n,Nonempty (StrictEmbedding (potentialOrder p).lt (ordinaryNotation.{0} g n).lt) := by
  obtain ⟨n,⟨e⟩⟩:=closedStageIntoOpen h
  let f:=stagePrefix g n 0
  let l:=liftPrefix g n 0
  let c:=ordinaryConstantEmbedding.{0} g n
  refine ⟨n,⟨?_⟩⟩
  exact {
    embed:=fun x=>c.embed (l.embed (f.embed (e.embed x)))
    injective:=fun x y he=>e.injective _ _ (f.injective _ _ (l.injective _ _ (c.injective _ _ he)))
    exact:=fun x y=>(c.exact _ _).trans ((l.exact _ _).trans ((f.exact _ _).trans (e.exact _ _))) }

theorem ordinaryNotationWO (g n : Nat) : IsWellOrder (ordinaryNotation.{0} g n).Carrier (ordinaryNotation.{0} g n).lt where
  wf:=ordinaryNotationWF g n
  trichotomous a b h h' := by
    let L:=alphabet.{0} g n
    let C:=ordinaryCollapse.{0} g n
    rcases (OrdinalAnalysis.OrdinaryBH.omegaOneOrder.{0}).total (value L C a) (value L C b) with e|e|e
    · exact valueInjective L C e
    · exact False.elim (h ((comparison L C a b).mpr e))
    · exact False.elim (h' ((comparison L C b a).mpr e))

def ordinaryStageType (g n : Nat) : Ordinal.{0} :=
  letI:=ordinaryNotationWO g n
  Ordinal.type (ordinaryNotation.{0} g n).lt

theorem ordinaryCofinalLower (g : Nat) :
    gradeNorm (g+2)≤⨆ n,ordinaryStageType g n := by
  rw [normClockCeiling,←aggregateGradeExact]
  apply Ordinal.iSup_le
  intro i
  obtain ⟨n,⟨e⟩⟩:=closedStageIntoOrdinary i.2.property
  let A:=ordinaryNotation.{0} g n
  letI:=ordinaryNotationWO g n
  letI:=orderWO (potentialOrder i.2.val) (potentialOrderWF i.2.val)
  let E : RelEmbedding (potentialOrder i.2.val).lt A.lt :=
    ⟨⟨e.embed,fun {_ _} h=>e.injective _ _ h⟩,fun {_ _}=>e.exact _ _⟩
  exact le_trans E.ordinal_type_le (Ordinal.le_iSup (ordinaryStageType g) n)

#print axioms closedStageIntoOrdinary
#print axioms ordinaryCofinalLower
end
end NativeLongAsk.OrderSemantic.OpenAggregate
