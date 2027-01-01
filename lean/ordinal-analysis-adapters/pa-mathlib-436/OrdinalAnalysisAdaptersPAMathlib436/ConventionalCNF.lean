import OrdinalAnalysis.Conventional
import OrdinalAnalysisAdaptersPAMathlib436.IntrinsicCNF

/-! The ordinary ε₀ grammar factors through actual ordinal values, using
only 0, ω-exponentiation, and addition. In particular, the semantic
meaning of an operation depends only on its arguments' ordinal values,
not on a higher-type object or a stored proof/program. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersPAMathlib436.IntrinsicCNF
open OrdinalAnalysis BeeperPA.Ordinal
open _root_.Ordinal
open scoped _root_.Ordinal
noncomputable section

abbrev conventionalBasis : FirstOrderOrdinalBasis signature Ordinal.{0} where
  sort _ := .ordinal
  primitive f args := by
    revert args
    refine Fin.cases ?_ (fun f' => ?_) f
    · intro _; exact some 0
    · refine Fin.cases ?_ (fun f'' => ?_) f'
      · intro args; exact (args ⟨0, by decide⟩).map (fun a => ω ^ a)
      · refine Fin.cases ?_ (fun i => Fin.elim0 i) f''
        intro args
        exact do
          let a ← args ⟨0, by decide⟩
          let b ← args ⟨1, by decide⟩
          pure (a+b)

def firstOrderOrdinalSemantics :
    Capability.Notation.FirstOrderOrdinalSemantics interpretation conventionalBasis where
  readout _ a := some a.val.value
  commutes f args := by
    revert args
    refine Fin.cases ?_ (fun f' => ?_) f
    · intro _; rfl
    · refine Fin.cases ?_ (fun f'' => ?_) f'
      · intro args
        change some (E0.omegaPow (args ⟨0, by decide⟩)).val.value =
          some (ω ^ (args ⟨0, by decide⟩).val.value)
        simp [E0.omegaPow,RawE0.value]
      · refine Fin.cases ?_ (fun i => Fin.elim0 i) f''
        intro args
        change some (E0.add (args ⟨0, by decide⟩) (args ⟨1, by decide⟩)).val.value =
          some ((args ⟨0, by decide⟩).val.value + (args ⟨1, by decide⟩).val.value)
        let a : E0 := args ⟨0, by decide⟩
        let b : E0 := args ⟨1, by decide⟩
        exact congrArg some (RawE0.rawAdd_value a.val b.val a.property b.property)

theorem ordinaryGroundEval (a : Closed) :
    conventionalBasis.interpretation.eval a = some (interpretation.eval a).val.value :=
  (firstOrderOrdinalSemantics.eval_exact a).symm

abbrev ordinalCut (_ : Fin signature.sortCount) (bound a : Ordinal.{0}) : Prop := a < bound

theorem epsilonClosed : conventionalBasis.ClosedAt ordinalCut ε₀ := by
  intro f
  refine Fin.cases ?_ (fun f' => ?_) f
  · intro args a hc he
    change some (0 : Ordinal.{0}) = some a at he
    change a < ε₀
    rw [← Option.some.inj he]
    exact (omega0_pos.trans (omega0_lt_epsilon 0))
  · refine Fin.cases ?_ (fun f'' => ?_) f'
    · intro args a hc he
      let x := args ⟨0, by decide⟩
      change x.map (fun o => ω ^ o) = some a at he
      cases hx : x with
      | none => simp [hx] at he
      | some b =>
        rw [hx] at he
        have hb : b < ε₀ := hc ⟨0, by decide⟩ b hx
        have h := (opow_lt_opow_iff_right one_lt_omega0).mpr hb
        simpa [Option.some.inj he] using h
    · refine Fin.cases ?_ (fun i => Fin.elim0 i) f''
      intro args a hc he
      let x := args ⟨0, by decide⟩
      let y := args ⟨1, by decide⟩
      change (do let u ← x; let v ← y; pure (u+v)) = some a at he
      cases hx : x with
      | none => simp [hx] at he
      | some b =>
        cases hy : y with
        | none => simp [hx,hy] at he
        | some c =>
          have hb : b < ε₀ := hc ⟨0, by decide⟩ b hx
          have hd : c < ε₀ := hc ⟨1, by decide⟩ c hy
          rw [hx,hy] at he
          have e : b+c=a := Option.some.inj he
          change a < ε₀
          rw [←e,←omega0_opow_epsilon 0]
          exact isPrincipal_add_omega0_opow _ (by simpa using hb) (by simpa using hd)

theorem epsilonLeastClosure :
    Capability.Calibration.FirstOrderLeastClosure conventionalBasis ordinalCut (· ≤ ·) ε₀ where
  closed := epsilonClosed
  least := by
    intro b hb
    have z : (0 : Ordinal.{0}) < b :=
      hb ⟨0, by decide⟩ (fun i => Fin.elim0 i) 0 (fun i => Fin.elim0 i) rfl
    have pow (a : Ordinal.{0}) (ha : a<b) : ω ^ a < b :=
      hb ⟨1, by decide⟩ (fun _ => some a) (ω ^ a)
        (fun _ _ e => (Option.some.inj e) ▸ ha) rfl
    by_contra! h
    obtain ⟨n, hn⟩ := lt_epsilon_zero.mp h
    have hi : ∀ n : Nat, (fun a : Ordinal.{0} => ω ^ a)^[n] 0 < b := by
      intro n
      induction n with
      | zero => exact z
      | succ n ih => rw [Function.iterate_succ_apply']; exact pow _ ih
    exact (not_lt_of_ge (le_of_lt (hi n))) hn

/-- A genuinely derived primitive, a ↦ ω^(a+a), expands to the fixed
ordinary basis; it is not a fresh opaque ordinal-valued operation. -/
abbrev doubledSignature : OperatorSignature where
  sortCount := 1
  symbols := [⟨[],0⟩,⟨[0],0⟩]

abbrev doubledBasis : FirstOrderOrdinalBasis doubledSignature Ordinal.{0} where
  sort _ := .ordinal
  primitive f args := by
    revert args
    refine Fin.cases ?_ (fun f' => ?_) f
    · intro _; exact some 0
    · refine Fin.cases ?_ (fun i => Fin.elim0 i) f'
      intro args
      exact (args ⟨0, by decide⟩).map (fun a => ω ^ (a+a))

abbrev doubledSortMap : Fin doubledSignature.sortCount → Fin signature.sortCount := fun _ => 0

def doubledExpansion :
    Capability.Operator.GroundBasisExpansion doubledBasis conventionalBasis doubledSortMap (fun _ => rfl) where
  expand f := by
    refine Fin.cases ?_ (fun f' => ?_) f
    · exact zero
    · refine Fin.cases ?_ (fun i => Fin.elim0 i) f'
      let x : Term (FirstOrderOrdinalBasis.ArgumentVariables doubledSortMap (1 : doubledSignature.Symbol)) :=
        .var ⟨⟨0, by decide⟩, rfl⟩
      exact pow (plus x x)
  exact f args := by
    revert args
    refine Fin.cases ?_ (fun f' => ?_) f
    · intro _; rfl
    · refine Fin.cases ?_ (fun i => Fin.elim0 i) f'
      intro args
      let x : Option Ordinal.{0} := args ⟨0, by decide⟩
      change x.map (fun a => ω ^ (a+a)) = ((do let a ← x; let b ← x; pure (a+b))).map (fun x => ω ^ x)
      cases x <;> rfl

#print axioms doubledExpansion

#print axioms epsilonLeastClosure

#print axioms conventionalBasis
#print axioms firstOrderOrdinalSemantics
#print axioms ordinaryGroundEval
end
end OrdinalAnalysisAdaptersPAMathlib436.IntrinsicCNF
