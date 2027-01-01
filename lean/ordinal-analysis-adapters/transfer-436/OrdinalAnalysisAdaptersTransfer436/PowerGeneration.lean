import OrdinalAnalysisAdaptersPAMathlib436.IntrinsicCNF
import OrdinalAnalysis.IndexedOrdinal
import OrdinalAnalysis.Conventional

/-!
# Generating classical Cantor normal forms from ordinal operations
Search terms · repeated summand | omega power | initial cut | indexed alphabet |
symbolic inequality | ground ordinal basis

The indexed signature uses just two labels. The binary constructor has
an independent ordinal domain condition excluding absorbed summands.
The order is transported from the literal tree comparator. These are
notation-level operations over ordinary ordinals.
-/
set_option autoImplicit false

namespace OrdinalAnalysisAdaptersPAMathlib436.PowerGeneration
open OrdinalAnalysis OrdinalAnalysisAdaptersPA436
open BeeperPA.Ordinal BeeperPA.Ordinal.Coding
open _root_.Ordinal
open scoped _root_.Ordinal
noncomputable section

abbrev alphabet : IndexedOrdinalSignature where
  arity
    | 0 => 0
    | _+1 => 2
  admitted n := n ≤ 1

abbrev Term := IndexedOrdinalTerm alphabet

def join (a b : Term) : Term := .app 1 (Fin.cases a (fun _ => b))

def spell : RawE0 → Term
  | .zero => .app 0 Fin.elim0
  | .cons e r => join (spell e) (spell r)

def readTree : Term → RawE0
  | .var x => nomatch x
  | .app 0 _ => .zero
  | .app (_+1) args => .cons (readTree (args (0 : Fin 2))) (readTree (args (1 : Fin 2)))

@[simp] theorem read_spell (a : RawE0) : readTree (spell a) = a := by
  induction a with
  | zero => rfl
  | cons e r he hr =>
    change RawE0.cons (readTree (spell e)) (readTree (spell r)) = _
    rw [he, hr]

/-- Above the leading exponent e, a summand would absorb ω^e. -/
theorem ordered_cons {e r : RawE0} (he : e.isCNF = true) (hr : r.isCNF = true) :
    (RawE0.cons e r).isCNF = true ↔ ω ^ e.value + r.value < ω ^ (e.value + 1) := by
  refine ⟨fun h => RawE0.head_upper _ _ (RawE0.ordered_of_cnf _ h), fun h => ?_⟩
  cases r with
  | zero => exact he
  | cons f s =>
    have hf : e.ltb f = false := by
      apply Bool.eq_false_iff.mpr
      intro hlt
      have hval := (RawE0.compare_cnf _ _ he (E0.isCNF_tail hr).1).mp hlt
      have hle : e.value + 1 ≤ f.value := _root_.Order.succ_le_of_lt hval
      exact not_lt_of_ge (((opow_le_opow_iff_right one_lt_omega0).mpr hle).trans
        ((RawE0.head_lower _ _).trans le_add_self)) h
    simp only [RawE0.isCNF, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨⟨hf, he⟩, hr⟩

variable (limit : Ordinal.{0})

def meaning : IndexedOrdinalInterpretation alphabet Ordinal.{0} where
  apply
    | 0, _ => if 0 < limit then some 0 else none
    | _+1, args =>
      let a := args (0 : Fin 2)
      let b := args (1 : Fin 2)
      let c := ω ^ a + b
      if c < ω ^ (a + 1) ∧ c < limit then some c else none

def terms : OrdinalAnalysis.Order Term where
  legal t := spell (readTree t) = t ∧ (readTree t).isCNF = true ∧ (readTree t).value < limit
  before s t := (readTree s).ltb (readTree t) = true

abbrev denotes := (meaning limit).Denotes (fun x : Empty => nomatch x)

theorem sound {t : Term} {x : Ordinal.{0}} (h : denotes limit t x) :
    (terms limit).legal t ∧ (readTree t).value = x := by
  induction h with
  | var x => exact nomatch x
  | app r args vals x legal _ eq ih =>
    change r ≤ 1 at legal
    match r with
    | 0 =>
      change (if 0 < limit then some 0 else none) = some x at eq
      split at eq
      · rename_i hb
        have he : (Fin.elim0 : Fin 0 → Term) = args := funext fun i => Fin.elim0 i
        exact ⟨⟨congrArg (OpenIndexedOrdinalTerm.app 0) he, rfl, hb⟩, Option.some.inj eq⟩
      · contradiction
    | 1 =>
      obtain ⟨⟨e₀,h₀,_⟩,v₀⟩ := ih (0 : Fin 2)
      obtain ⟨⟨e₁,h₁,_⟩,v₁⟩ := ih (1 : Fin 2)
      change (if ω ^ vals (0 : Fin 2) + vals (1 : Fin 2) < ω ^ (vals (0 : Fin 2) + 1) ∧ ω ^ vals (0 : Fin 2) + vals (1 : Fin 2) < limit
        then some (ω ^ vals (0 : Fin 2) + vals (1 : Fin 2)) else none) = some x at eq
      rw [← v₀, ← v₁] at eq
      split at eq
      · rename_i hb
        refine ⟨⟨?_, (ordered_cons h₀ h₁).mpr hb.1, hb.2⟩, Option.some.inj eq⟩
        change join (spell (readTree (args (0 : Fin 2)))) (spell (readTree (args (1 : Fin 2)))) = _
        rw [e₀, e₁]
        apply congrArg (OpenIndexedOrdinalTerm.app 1)
        funext i
        refine Fin.cases rfl (fun j => ?_) i
        exact Fin.cases rfl (fun k => Fin.elim0 k) j
      · contradiction
    | _+2 => omega

theorem complete (a : RawE0) (ha : a.isCNF = true) (hlt : a.value < limit) :
    denotes limit (spell a) a.value := by
  induction a with
  | zero =>
    refine .app 0 _ Fin.elim0 _ (by decide) (fun i => Fin.elim0 i) ?_
    exact ite_eq_left hlt
  | cons e r ihe ihr =>
    obtain ⟨he, hr⟩ := E0.isCNF_tail ha
    have h₀ : e.value < limit :=
      ((right_le_opow _ one_lt_omega0).trans (RawE0.head_lower _ _)).trans_lt hlt
    have h₁ : r.value < limit := le_add_self.trans_lt hlt
    refine .app 1 _ (Fin.cases e.value (fun _ => r.value) : Fin 2 → Ordinal.{0}) _ (by decide) ?_ ?_
    · intro i
      refine Fin.cases (ihe he h₀) (fun j => ?_) i
      exact Fin.cases (ihr hr h₁) (fun k => Fin.elim0 k) j
    · exact ite_eq_left ⟨(ordered_cons he hr).mp ha, hlt⟩

theorem indexed : Capability.Notation.IndexedOrdinalGeneration (meaning limit) (terms limit)
    (fun t => (readTree t.val).value) where
  domain t := by
    constructor
    · rintro ⟨he, hc, hl⟩
      exact ⟨_, he ▸ complete limit _ hc hl⟩
    · rintro ⟨_, h⟩
      exact (sound limit h).1
  valueExact t := by
    rw [← t.property.1]
    rw [read_spell]
    exact complete limit _ t.property.2.1 t.property.2.2

/-- Restricting the labels leaves exactly the previously published CNF
order, including the same strict comparison on legal terms. -/
def treeIso (O : OrdinalAnalysis.Order RawE0)
    (legal : ∀ x, O.legal x ↔ x.isCNF = true ∧ x.value < limit)
    (before : ∀ x y, O.before x y ↔ x.ltb y = true) :
    Capability.Notation.OrderIsomorphism (terms limit) O where
  forward := {
    embed := fun a => ⟨readTree a.val, (legal _).mpr a.property.2⟩
    injective := fun a b h => Subtype.ext
      (a.property.1.symm.trans ((congrArg spell (congrArg Subtype.val h)).trans b.property.1))
    exact := fun _ _ => before _ _
  }
  inverse a := ⟨spell a.val, by
    change spell (readTree (spell a.val)) = spell a.val ∧ _
    rw [read_spell]
    exact ⟨rfl, (legal _).mp a.property⟩⟩
  leftInverse a := Subtype.ext a.property.1
  rightInverse a := Subtype.ext (read_spell _)

def fullIso : Capability.Notation.OrderIsomorphism (terms ε₀) e0Order :=
  treeIso _ _ (fun x => ⟨fun h => ⟨h, RawE0.value_lt_epsilon x⟩, And.left⟩) (fun _ _ => Iff.rfl)

def powersIso : Capability.Notation.OrderIsomorphism (terms (ω ^ ω)) (cutOrder (tower 2)) :=
  treeIso _ _ (fun x => by
    rw [← omegaOmega_value]
    exact ⟨fun h => ⟨h.1, (RawE0.compare_cnf _ _ h.1 (tower_cnf 2)).mp h.2⟩,
      fun h => ⟨h.1, (RawE0.compare_cnf _ _ h.1 (tower_cnf 2)).mpr h.2⟩⟩)
    (fun _ _ => Iff.rfl)

open IntrinsicCNF

/-- Partial readout for the finite-power grammar. The membership test
uses the published comparator on trees. -/
def small (a : E0) : Bool := a.val.ltb (tower 2)

theorem small_iff (a : E0) : small a = true ↔ a.val.value < ω ^ ω := by
  rw [← omegaOmega_value]
  exact RawE0.compare_cnf _ _ a.property (tower_cnf 2)

def readout (a : E0) : Option Ordinal.{0} :=
  if small a then some a.val.value else none

def canonicalPowers : OrdinalAnalysis.Order Closed where
  legal t := notationOrder.legal t ∧ small (interpretation.eval t) = true
  before := notationOrder.before

def intrinsicPowers : Capability.Notation.IntrinsicOperatorGeneration interpretation 0
    readout (· < ·) canonicalPowers where
  normalize t := if small (interpretation.eval t) then some (normal t) else none
  domain t := by unfold readout; split <;> rfl
  normal t u h := by
    split at h
    · rename_i hs
      cases Option.some.inj h
      exact ⟨intrinsic.normal t _ rfl, by rw [evalNormal]; exact hs⟩
    · contradiction
  legalExact t := by
    change (normal t = t ∧ small (interpretation.eval t) = true) ↔ _
    split <;> simp_all
  valuePreserved t u h := by
    split at h
    · cases Option.some.inj h
      rw [evalNormal]
    · contradiction
  canonicalEquality t u ht hu := by
    simp only [readout, ht.2, hu.2, ↓reduceIte]
    exact intrinsic.canonicalEquality t u ht.1 hu.1
  compare t u a b ht hu h₁ h₂ := by
    simp only [readout, ht.2, hu.2, ↓reduceIte] at h₁ h₂
    exact intrinsic.compare t u a b ht.1 hu.1 h₁ h₂

def finitePowersIso :
    Capability.Notation.OrderIsomorphism canonicalPowers (cutOrder (tower 2)) where
  forward := {
    embed := fun a => ⟨(interpretation.eval a.val).val, (interpretation.eval a.val).property,
      a.property.2⟩
    injective := by
      intro a b h
      apply Subtype.ext
      exact congrArg (fun x : notationOrder.Carrier => x.val) (canonicalIso.forward.injective ⟨a.val, a.property.1⟩
        ⟨b.val, b.property.1⟩ (Subtype.ext (congrArg (fun x : (cutOrder (tower 2)).Carrier => x.val) h)))
    exact := fun _ _ => Iff.rfl
  }
  inverse a := ⟨encode a.val, (canonicalIso.inverse ⟨a.val, a.property.1⟩).property, by
    rw [evalEncode _ a.property.1]
    exact a.property.2⟩
  leftInverse a := Subtype.ext a.property.1
  rightInverse a := Subtype.ext (congrArg (fun x : E0 => x.val) (evalEncode _ a.property.1))

theorem finiteExists : ∃ ρ, finiteValuation ρ :=
  ⟨fun _ _ => E0.zero, omega0_pos⟩

theorem symbolicPowers : Capability.Notation.SymbolicComparison interpretation finiteValuation
    (fun a b : E0 => a.val.value < b.val.value ∧ b.val.value < ω ^ ω)
      (plus IntrinsicCNF.omega naturalVariable) omegaSquared where
  valid ρ h := by
    refine ⟨omegaPlusFinite.valid ρ h, ?_⟩
    simp only [omegaSquared, IntrinsicCNF.one, evalPlusValue, evalPowValue, evalZeroValue, opow_zero,
      one_add_one_eq_two]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr (by exact_mod_cast natCast_lt_omega0 2)

/-! The ground basis has no reference to a cutoff in its definition.
Exponentiation admits only finite arguments. Ordinary ordinal addition
has its full domain. -/

def finitePower (a : Ordinal.{0}) : Option Ordinal.{0} :=
  if a < ω then some (ω ^ a) else none

abbrev basis : FirstOrderOrdinalBasis signature Ordinal.{0} where
  sort _ := .ordinal
  primitive f args := by
    revert args
    refine Fin.cases ?_ (fun f' => ?_) f
    · intro _; exact some 0
    · refine Fin.cases ?_ (fun f'' => ?_) f'
      · intro args; exact (args ⟨0, by decide⟩).bind finitePower
      · refine Fin.cases ?_ (fun i => Fin.elim0 i) f''
        intro args
        exact do
          let a ← args ⟨0, by decide⟩
          let b ← args ⟨1, by decide⟩
          pure (a+b)

theorem readPower (a : E0) :
    readout (E0.omegaPow a) = (readout a).bind finitePower := by
  have hω : (ω : Ordinal.{0}) ≤ ω ^ ω := right_le_opow _ one_lt_omega0
  have he : (E0.omegaPow a).val.value = ω ^ a.val.value := by
    simp [E0.omegaPow, RawE0.value]
  simp only [readout, small_iff, he, opow_lt_opow_iff_right one_lt_omega0]
  by_cases h : a.val.value < ω
  · simp [h, h.trans_le hω, finitePower]
  · by_cases h' : a.val.value < ω ^ ω <;> simp [h, h', finitePower]

theorem readSum (a b : E0) :
    readout (E0.add a b) = (do
      let x ← readout a
      let y ← readout b
      pure (x+y)) := by
  have he : (E0.add a b).val.value = a.val.value + b.val.value :=
    RawE0.rawAdd_value _ _ a.property b.property
  have hs : a.val.value + b.val.value < ω ^ ω ↔
      a.val.value < ω ^ ω ∧ b.val.value < ω ^ ω :=
    ⟨fun h => ⟨le_self_add.trans_lt h, le_add_self.trans_lt h⟩,
     fun h => isPrincipal_add_omega0_opow _ h.1 h.2⟩
  simp only [readout, small_iff, he, hs]
  split_ifs <;> first | rfl | grind

def semantics : Capability.Notation.FirstOrderOrdinalSemantics interpretation basis where
  readout _ := readout
  commutes f args := by
    revert args
    refine Fin.cases ?_ (fun f' => ?_) f
    · intro _; rfl
    · refine Fin.cases ?_ (fun f'' => ?_) f'
      · intro args; exact readPower (args ⟨0, by decide⟩)
      · refine Fin.cases ?_ (fun i => Fin.elim0 i) f''
        intro args; exact readSum (args ⟨0, by decide⟩) (args ⟨1, by decide⟩)

abbrev below (_ : Fin signature.sortCount) (bound a : Ordinal.{0}) := a < bound

theorem closed : basis.ClosedAt below (ω ^ ω) := by
  intro f
  refine Fin.cases ?_ (fun f' => ?_) f
  · intro _ a _ he
    change some (0 : Ordinal.{0}) = some a at he
    rw [← Option.some.inj he]
    exact opow_pos _ omega0_pos
  · refine Fin.cases ?_ (fun f'' => ?_) f'
    · intro args a _ he
      let x := args ⟨0, by decide⟩
      change x.bind finitePower = some a at he
      obtain ⟨y, _, h⟩ := Option.bind_eq_some_iff.mp he
      unfold finitePower at h
      split at h
      · rename_i hy
        rw [← Option.some.inj h]
        exact (opow_lt_opow_iff_right one_lt_omega0).mpr hy
      · contradiction
    · refine Fin.cases ?_ (fun i => Fin.elim0 i) f''
      intro args a hc he
      let x := args ⟨0, by decide⟩
      let y := args ⟨1, by decide⟩
      change (do let u ← x; let v ← y; pure (u+v)) = some a at he
      obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨v,hv,heq⟩ := Option.bind_eq_some_iff.mp h
      have h' : u + v = a := Option.some.inj heq
      rw [← h']
      exact isPrincipal_add_omega0_opow _ (hc ⟨0, by decide⟩ u hu) (hc ⟨1, by decide⟩ v hv)

theorem least : Capability.Calibration.FirstOrderLeastClosure basis below (· ≤ ·) (ω ^ ω) where
  closed := closed
  least b hb := by
    by_contra! h
    obtain ⟨a,ha,hv⟩ := RawE0.complete b (h.trans (by
      rw [← omegaOmega_value]
      exact RawE0.value_lt_epsilon _))
    have ev : basis.interpretation.eval (encode a) = some b := by
      rw [← semantics.eval_exact]
      change readout (interpretation.eval (encode a)) = _
      rw [evalEncode _ ha]
      simp only [readout, small_iff, hv, h, ↓reduceIte]
    exact (lt_irrefl b) (FirstOrderOrdinalBasis.closedEval hb (encode a) b ev)

end
end OrdinalAnalysisAdaptersPAMathlib436.PowerGeneration
