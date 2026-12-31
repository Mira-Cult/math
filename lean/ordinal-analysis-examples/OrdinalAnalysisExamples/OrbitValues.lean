import OrdinalAnalysisMathlib.HaltingPivot
import Mathlib.SetTheory.Ordinal.Family

/-! Exact ordinary ordinal computations underlying Art1 9.4 and 9.5.
The halting orbit has bounded stage observation only; its ordinary
value is the supremum of finite ordinal sums, not a test of ordinates
inside the language. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.OrbitValues
open Ordinal
open Denumerable Encodable
open OrdinalProperties.LimitPosition.Halting

noncomputable def partialSum (e : Nat) (a : Ordinal.{0}) : Nat → Ordinal.{0}
  | 0 => 0
  | n+1 => partialSum e a n + (if stage e n then a else 1)

noncomputable def switched (e : Nat) (a : Ordinal.{0}) : Ordinal.{0} :=
  ⨆ n : Nat, partialSum e a n

theorem prefixNever (e : Nat) (a : Ordinal.{0}) (never : ∀ n, stage e n = false) :
    ∀ n, partialSum e a n = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [partialSum,ih,never,Nat.cast_succ]

theorem switchedNever (e : Nat) (a : Ordinal.{0}) (never : ∀ n, stage e n = false) :
    switched e a = ω := by
  unfold switched
  simp [prefixNever e a never,iSup_natCast]

theorem prefixBound (e : Nat) (a : Ordinal.{0}) (ha : 1 ≤ a) :
    ∀ n, partialSum e a n ≤ a * n := by
  intro n
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [partialSum,Nat.cast_succ,mul_add_one]
    exact add_le_add ih (by split <;> simp_all)

theorem tailBound (e : Nat) (a : Ordinal.{0}) (k : Nat)
    (hit : stage e k = true) :
    ∀ m, a*m ≤ partialSum e a (k+m) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    change a * (↑(m+1) : Ordinal.{0}) ≤ partialSum e a (Nat.succ (k+m))
    rw [partialSum,Nat.cast_succ,mul_add_one,
      ite_eq_left (stageMono e k (k+m) (by omega) hit)]
    exact add_le_add ih le_rfl

theorem switchedHalt (e : Nat) (a : Ordinal.{0}) (ha : 1 ≤ a) (hit : ∃ n, stage e n = true) :
    switched e a = a * ω := by
  obtain ⟨k,hk⟩ := hit
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    exact (prefixBound e a ha n).trans (mul_le_mul_right (natCast_lt_omega0 n).le a)
  · rw [← iSup_mul_natCast]
    apply Ordinal.iSup_le
    intro m
    exact (tailBound e a k hk m).trans (Ordinal.le_iSup (partialSum e a) (k+m))

theorem switchCases (e : Nat) (a : Ordinal.{0}) (ha : 1 ≤ a) :
    (∃ n, stage e n = true) ∧ switched e a = a*ω ∨
    (∀ n, stage e n = false) ∧ switched e a = ω := by
  classical
  by_cases hit : ∃ n, stage e n = true
  · exact Or.inl ⟨hit,switchedHalt e a ha hit⟩
  · have never : ∀ n, stage e n = false := by
      intro n
      cases e : stage e n
      · rfl
      · exact False.elim (hit ⟨n,e⟩)
    exact Or.inr ⟨never,switchedNever e a never⟩

theorem omegaSwitch (e : Nat) :
    (∃ n, stage e n = true) ∧ switched e (ω+1) = ω*ω ∨
    (∀ n, stage e n = false) ∧ switched e (ω+1) = ω := by
  have h : 1 ≤ (ω : Ordinal.{0})+1 := by
    exact (one_lt_omega0.le).trans (le_self_add)
  have m : (ω+1 : Ordinal.{0})*ω = ω*ω :=
    add_mul_of_isSuccLimit one_add_omega0 isSuccLimit_omega0
  simpa [m] using switchCases e (ω+1) h

theorem midStrict : (ω : Ordinal.{0}) < ω+ω ∧ (ω : Ordinal.{0})+ω < ω*ω := by
  constructor
  · exact lt_add_of_pos_right (ω : Ordinal.{0}) omega0_pos
  · rw [← Ordinal.mul_two]
    exact mul_lt_mul_of_pos_left (ofNat_lt_omega0 2) omega0_pos

theorem noHaltDecision (d : Nat → Bool) (comp : Computable d)
    (correct : ∀ e, d e = true ↔ ∃ n, stage e n = true) : False := by
  have comp' : Computable (fun c : Nat.Partrec.Code => d (encode c)) := comp.comp Computable.encode
  have pred : ComputablePred (fun c : Nat.Partrec.Code => d (encode c) = true) := by
    refine ⟨inferInstance,comp'.of_eq ?_⟩
    intro c; simp
  apply ComputablePred.halting_problem 0
  apply pred.of_eq
  intro c
  rw [correct,stageComplete]
  simp

/-- Codes for W, W+W, and all halting-dependent H_e, in the actual
bounded-orbit fragment. The grammar has no ordinal comparison test. -/
noncomputable def value (c : Nat) : Ordinal.{0} :=
  if c = 0 then ω else if c = 1 then ω+ω else switched (c-2) (ω+1)

/-- A small literal subgrammar: constant orbit and switched bounded
halting observation, both instances of the displayed Orbit operator.
An orbit returns the sum of its observations plus one. -/
inductive Expr where
  | zero
  | add (a b : Expr)
  | constantOrbit (a : Expr)
  | boundedOrbit (e : Nat) (a : Expr)

noncomputable def Expr.ordinalValue : Expr → Ordinal.{0}
  | .zero => 0
  | .add a b => a.ordinalValue + b.ordinalValue
  | .constantOrbit a => (a.ordinalValue + 1) * ω
  | .boundedOrbit e a => switched e (a.ordinalValue+1)

def orbitSyntax (c : Nat) : Expr :=
  let W := Expr.constantOrbit .zero
  if c=0 then W else if c=1 then .add W W else .boundedOrbit (c-2) W

theorem syntaxValue (c : Nat) : (orbitSyntax c).ordinalValue = value c := by
  unfold orbitSyntax value
  split
  · simp [Expr.ordinalValue]
  · split <;> simp [Expr.ordinalValue]

theorem valueH (e : Nat) : value (e+2) = switched e (ω+1) := by
  unfold value
  rw [ite_eq_right (by omega : e+2 ≠ 0),ite_eq_right (by omega : e+2 ≠ 1)]
  simp

theorem noOrdinalEquality (eq : Nat → Nat → Bool) (comp : Computable₂ eq)
    (correct : ∀ a b, eq a b = true ↔ value a = value b) : False := by
  let d := fun e : Nat => !(eq (e+2) 0)
  have dc : Computable d := Primrec.not.to_comp.comp (comp.comp
    ((Primrec.nat_add.comp Primrec.id (Primrec.const 2)).to_comp) (Computable.const 0))
  apply noHaltDecision d dc
  intro e
  unfold d
  cases h : eq (e+2) 0
  · simp
    rcases omegaSwitch e with ⟨hit,_⟩|⟨never,ne⟩
    · exact hit
    · have yes := (correct (e+2) 0).mpr (by rw [valueH,ne]; simp [value])
      rw [h] at yes; contradiction
  · simp
    intro n
    cases hit : stage e n
    · rfl
    exfalso
    have ne := switchedHalt e (ω+1) (by exact (one_lt_omega0.le).trans le_self_add) ⟨n,hit⟩
    have m : (ω+1 : Ordinal.{0})*ω = ω*ω :=
      add_mul_of_isSuccLimit one_add_omega0 isSuccLimit_omega0
    have eqv := (correct _ _).mp h
    rw [valueH,ne,m] at eqv
    have lt := midStrict.1.trans midStrict.2
    apply lt.ne
    simpa [value] using eqv.symm

theorem noOrdinalTieBreak (lt : Nat → Nat → Bool) (comp : Computable₂ lt)
    (asym : ∀ a b, lt a b = true → lt b a = false)
    (preserve : ∀ a b, value a < value b → lt a b = true) : False := by
  let d := fun e : Nat => lt 1 (e+2)
  have dc : Computable d := comp.comp (Computable.const 1)
    (Primrec.nat_add.comp Primrec.id (Primrec.const 2)).to_comp
  apply noHaltDecision d dc
  intro e
  rcases omegaSwitch e with ⟨hit,eq⟩|⟨never,eq⟩
  · have low : value 1 < value (e+2) := by rw [valueH,eq]; simpa [value] using midStrict.2
    exact iff_of_true (preserve _ _ low) hit
  · have low : value (e+2) < value 1 := by rw [valueH,eq]; simp [value,midStrict.1]
    have falseVal := asym _ _ (preserve _ _ low)
    unfold d
    rw [falseVal]
    simp
    exact never

/-- The precise grammar hypotheses of Art1 9.5. All codes here are
closed expressions admitted at one fixed grade; no operation reads
the value map. -/
structure ClosedOrbitLanguage where
  value : Nat → Ordinal.{0}
  W : Nat
  V : Nat → Nat
  H : Nat → Nat → Nat
  H_comp : Computable₂ H
  W_value : value W = ω
  V_value : ∀ t, value (V t) = (value t+2)*ω
  H_value : ∀ e t, value (H e t) = switched e (value t+2)

theorem noExtensionalMajorant (L : ClosedOrbitLanguage) (ceiling : Ordinal.{0})
    (cofinal : ∀ a, (∀ t, L.value t ≤ a) → ceiling ≤ a)
    (targetValue : Nat → Ordinal.{0})
    (valid : Nat → Prop)
    (eq : Nat → Nat → Bool) (eqComp : Computable₂ eq)
    (eqExact : ∀ a b, valid a → valid b → (eq a b = true ↔ targetValue a = targetValue b))
    (M : Nat → Nat) (mc : Computable M)
    (Mvalid : ∀ t, valid (M t))
    (major : ∀ t, L.value t ≤ targetValue (M t))
    (lower : ∀ t, targetValue (M t) < ceiling)
    (ext : ∀ t u, L.value t = L.value u → targetValue (M t) = targetValue (M u)) : False := by
  have upperEquality (t : Nat) : targetValue (M (L.V t)) = targetValue (M L.W) := by
    by_contra different
    let d := fun e : Nat => !(eq (M (L.H e t)) (M L.W))
    have hc : Computable (fun e => L.H e t) := L.H_comp.comp Computable.id (Computable.const t)
    have dc : Computable d :=
      Primrec.not.to_comp.comp (eqComp.comp (mc.comp hc) (Computable.const (M L.W)))
    apply noHaltDecision d dc
    intro e
    have a1 : 1 ≤ L.value t + 2 := by
      have nle : (1 : Ordinal.{0}) ≤ 2 := by exact_mod_cast (show 1 ≤ (2:Nat) by omega)
      exact nle.trans le_add_self
    rcases switchCases e (L.value t+2) a1 with ⟨hit,h⟩|⟨never,h⟩
    · have eqv : L.value (L.H e t) = L.value (L.V t) := by rw [L.H_value,h,L.V_value]
      have mv := ext _ _ eqv
      have bad : eq (M (L.H e t)) (M L.W) = false := by
        apply Bool.eq_false_iff.mpr
        intro e
        exact different (mv.symm.trans ((eqExact _ _ (Mvalid _) (Mvalid _)).mp e))
      exact iff_of_true (by simp [d,bad]) hit
    · have eqv : L.value (L.H e t) = L.value L.W := by rw [L.H_value,h,L.W_value]
      have good := (eqExact _ _ (Mvalid _) (Mvalid _)).mpr (ext _ _ eqv)
      unfold d
      rw [good]
      simp
      exact never
  have bnd : ∀ t, L.value t ≤ targetValue (M L.W) := by
    intro t
    have le : L.value t ≤ (L.value t+2)*ω :=
      le_self_add.trans (Ordinal.le_mul_left _ omega0_pos)
    rw [← L.V_value] at le
    exact le.trans ((major _).trans (le_of_eq (upperEquality t)))
  exact (not_lt_of_ge (cofinal _ bnd)) (lower L.W)

#print axioms noExtensionalMajorant
#print axioms noOrdinalEquality
#print axioms noOrdinalTieBreak
#print axioms omegaSwitch
#print axioms midStrict
end OrdinalProperties.OrbitValues
