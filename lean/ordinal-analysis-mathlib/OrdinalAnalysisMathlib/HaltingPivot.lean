import ArithmeticCodingMathlib.PrimrecBridge
import OrdinalAnalysisMathlib.LimitPositionPR
import Mathlib.Computability.Halting

/-! Optional standard computability adapter for Article 1 Proposition 9.7.
Mathlib's independently formalized universal bounded evaluator supplies
the actual PR halt-by-stage test. The code conversion theorem then
produces a literal repository PR comparator, with no abstract
undecidability hypothesis in the resulting theorem. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.LimitPosition.Halting
open Denumerable Encodable
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Aperture Bridge Aperture.ComputabilityBridge

/-- Fixed input zero, as in Mathlib's standard halting theorem. -/
def stage (e n : Nat) : Bool := (evaln n (ofNat Code e) 0).isSome

theorem stagePrimitive : Primrec₂ stage := by
  unfold Primrec₂ stage
  exact Primrec.option_isSome.comp (primrec_evaln.comp
    ((Primrec.snd.pair ((Primrec.ofNat Code).comp Primrec.fst)).pair (Primrec.const 0)))

def numericalStage (e n : Nat) : Nat := bif stage e n then 1 else 0

theorem numericalPrim : Primrec₂ numericalStage := by
  exact Primrec.cond stagePrimitive (Primrec.const 1) (Primrec.const 0)

theorem literalStage : ∃ h : PR 2, haltTest h = stage := by
  obtain ⟨h,eq⟩ := literalPR₂ numericalPrim
  refine ⟨h,?_⟩
  funext e n
  unfold haltTest
  rw [eq,numericalStage]
  cases stage e n <;> rfl

theorem stageMono (e i j : Nat) (le : i ≤ j) (h : stage e i = true) :
    stage e j = true := by
  unfold stage at h ⊢
  cases ei : evaln i (ofNat Code e) 0 with
  | none => simp [ei] at h
  | some v =>
    have hit : v ∈ evaln i (ofNat Code e) 0 := by simp [ei]
    have h2 := evaln_mono le hit
    cases ej : evaln j (ofNat Code e) 0 <;> simp_all

theorem stageComplete (e : Nat) :
    (∃ n, stage e n = true) ↔ (eval (ofNat Code e) 0).Dom := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨n,h⟩
    unfold stage at h
    cases en : evaln n (ofNat Code e) 0 with
    | none => simp [en] at h
    | some v => exact ⟨v,evaln_sound (k := n) (by simp [en])⟩
  · rintro ⟨v,h⟩
    obtain ⟨n,hn⟩ := evaln_complete.mp h
    exact ⟨n,by unfold stage; cases e : evaln n (ofNat Code _) 0 <;> simp_all⟩

theorem triangularPrim : Primrec Aperture.Batch.tri := by
  have base : @Nat.Primrec' 0 (fun _ => 0) := Nat.Primrec'.const 0
  have step : @Nat.Primrec' 2 (fun v => v.head + v.tail.head + 1) :=
    Nat.Primrec'.succ.comp₁ _ Nat.Primrec'.add
  have prec := Nat.Primrec'.prec base step
  apply Nat.Primrec'.prim_iff₁.mp
  apply prec.of_eq
  intro v
  simp only [List.Vector.head_cons,List.Vector.tail_cons]
  generalize v.head = n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Aperture.Batch.tri]
    omega

theorem pivotPrim : Primrec pivot := by
  exact Primrec.succ.comp (triangularPrim.comp Primrec.succ)

theorem noComputableDispatcher (dispatch : Nat → Bool) (comp : Computable dispatch)
    (succ : ∀ p, successorPosition stage p → dispatch p = true)
    (lim : ∀ p, limitPosition stage p → dispatch p = false) : False := by
  have comp' : Computable (fun c : Code => dispatch (pivot (encode c))) :=
    comp.comp (pivotPrim.to_comp.comp Computable.encode)
  have pred : ComputablePred (fun c : Code => dispatch (pivot (encode c)) = true) := by
    refine ⟨inferInstance, comp'.of_eq ?_⟩
    intro c
    simp
  apply ComputablePred.halting_problem 0
  apply pred.of_eq
  intro c
  rw [dispatcherDecides stage stageMono dispatch succ lim,stageComplete]
  simp

/-- Complete concrete version of the paper result: the order is literal
PR, has exact ω³ tree-rank, and no computable successor/limit dispatcher.
Its noncomputability uses the imported, checked halting theorem, not
an abstract assumption. -/
theorem concreteLimitObstruction :
    ∃ h : PR 2,
      WellFounded (before (haltTest h)) ∧
      (∀ a b, a = b ∨ before (haltTest h) a b ∨ before (haltTest h) b a) ∧
      (∀ a b c, before (haltTest h) a b → before (haltTest h) b c → before (haltTest h) a c) ∧
      (∀ a, ¬before (haltTest h) a a) ∧
      (∀ a b, test (comparator h) a b = if before (haltTest h) a b then 1 else 0) ∧
      (Cover.LeRank (topRel (before (haltTest h))) (topRel lex)
        (topWF (beforeWF (haltTest h))) none none ∧
       Cover.LeRank (topRel lex) (topRel (before (haltTest h)))
        (topWF lexWF) none none) ∧
      ∀ dispatch : Nat → Bool, Computable dispatch →
        (∀ p, successorPosition (haltTest h) p → dispatch p = true) →
        (∀ p, limitPosition (haltTest h) p → dispatch p = false) → False := by
  obtain ⟨h,eq⟩ := literalStage
  refine ⟨h,beforeWF _,beforeLinear _,fun _ _ _ => beforeTrans _,beforeIrr _,comparatorExact h,typeOmegaCubed _,?_⟩
  rw [eq]
  exact noComputableDispatcher

#print axioms stagePrimitive
#print axioms literalStage
#print axioms noComputableDispatcher
#print axioms concreteLimitObstruction
end OrdinalProperties.LimitPosition.Halting
