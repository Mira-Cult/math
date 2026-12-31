import OrdinalAnalysisAdaptersPAMathlib436.Notation
import OrdinalAnalysis.Autonomous

/-! Intrinsic finite-tower exhaustion of the conventional PA/ACA₀ CNF
notation. The cuts are the actual literal PR cuts on the same code space,
not a list of source proofs. Object-theoretic WO of the cuts is separate. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersPAMathlib436
open OrdinalAnalysis OrdinalAnalysisAdaptersPA436
open BeeperPA.Ordinal BeeperPA.Ordinal.Coding
open _root_.Ordinal
open scoped _root_.Ordinal

def towerCut (n : Nat) (a : RawE0) : Prop := (cutOrder (tower n)).legal a

theorem towerValue_strictMono : StrictMono (fun n => (tower n).value) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact (RawE0.compare_cnf _ _ (tower_cnf n) (tower_cnf (n+1))).mp (tower_strict n)

theorem towerValue_cofinal (a : Ordinal.{0}) (ha : a < ε₀) :
    ∃ n, a < (tower n).value := by
  obtain ⟨n, h⟩ := (lt_epsilon_zero.mp ha)
  cases n with
  | zero => simp at h
  | succ n =>
    refine ⟨n, ?_⟩
    rw [tower_value]
    simpa [Function.iterate_succ_apply] using h

theorem e0TowerExhaustion : Capability.Notation.InitialSegmentExhaustion e0Order towerCut where
  subset _ _ h := h.1
  nested n m h a ha := by
    exact ⟨ha.1,(RawE0.compare_cnf _ _ ha.1 (tower_cnf m)).mpr
      (((RawE0.compare_cnf _ _ ha.1 (tower_cnf n)).mp ha.2).trans_le
        (towerValue_strictMono.monotone h))⟩
  initial n a b ha hb hlt := ⟨ha, RawE0.ltb_trans a b (tower n) hlt hb.2⟩
  exhaustive a ha := by
    obtain ⟨n,h⟩ := towerValue_cofinal a.value (RawE0.value_lt_epsilon a)
    exact ⟨n,ha,(RawE0.compare_cnf _ _ ha (tower_cnf n)).mpr h⟩

theorem omegaOmegaAddClosed (a b : (cutOrder (tower 2)).Carrier) :
    (cutOrder (tower 2)).legal (E0.add ⟨a.val,a.property.1⟩ ⟨b.val,b.property.1⟩).val := by
  let x : E0 := ⟨a.val,a.property.1⟩
  let y : E0 := ⟨b.val,b.property.1⟩
  refine ⟨(E0.add x y).property, ?_⟩
  apply (RawE0.compare_cnf _ _ (E0.add x y).property (tower_cnf 2)).mpr
  change (E0.rawAdd a.val b.val).value < (tower 2).value
  rw [RawE0.rawAdd_value _ _ a.property.1 b.property.1, omegaOmega_value]
  apply isPrincipal_add_omega0_opow
  · rw [← omegaOmega_value]
    exact (RawE0.compare_cnf _ _ a.property.1 (tower_cnf 2)).mp a.property.2
  · rw [← omegaOmega_value]
    exact (RawE0.compare_cnf _ _ b.property.1 (tower_cnf 2)).mp b.property.2

def omegaOmegaAddOperation : Capability.Notation.NotationOperation (cutOrder (tower 2))
    (fun a => a.val.value)
    (fun p : (cutOrder (tower 2)).Carrier × (cutOrder (tower 2)).Carrier => p.1.val.value + p.2.val.value)
    (fun _ => True) where
  compute p := some ⟨(E0.add ⟨p.1.val,p.1.property.1⟩ ⟨p.2.val,p.2.property.1⟩).val,
    omegaOmegaAddClosed p.1 p.2⟩
  exactDomain _ := ⟨fun _ => trivial, fun _ => rfl⟩
  exactValue p a h := by
    have e := Option.some.inj h
    rw [←e]
    exact RawE0.rawAdd_value _ _ p.1.property.1 p.2.property.1

/-- The actual finite CNF coding used for the exponents in RCA₀ / WKL₀. -/
theorem finiteExpr_cnf (n : Nat) : (finiteExpr n).isCNF = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change (RawE0.cons .zero (.cons .zero (finiteExpr n))).isCNF = true
      simp only [RawE0.isCNF, RawE0.ltb_irrefl, Bool.not_false, Bool.true_and]
      exact ih

theorem finiteExpr_value (n : Nat) : (finiteExpr n).value = (n : Ordinal.{0}) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finiteExpr, RawE0.value, opow_zero, ih, Nat.cast_succ]
    exact_mod_cast (Nat.add_comm 1 n)

def powerBound (n : Nat) : RawE0 := .cons (finiteExpr n) .zero

theorem powerBound_cnf (n : Nat) : (powerBound n).isCNF = true := finiteExpr_cnf n

theorem powerBound_value (n : Nat) : (powerBound n).value = ω ^ (n : Ordinal.{0}) := by
  simp [powerBound, RawE0.value, finiteExpr_value]

theorem powerBound_lt_omegaOmega (n : Nat) : (powerBound n).value < (tower 2).value := by
  rw [powerBound_value, omegaOmega_value]
  exact (opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 n)

def powerCut (n : Nat) (a : RawE0) : Prop := (cutOrder (powerBound n)).legal a

theorem omegaOmegaExhaustion : Capability.Notation.InitialSegmentExhaustion
    (cutOrder (tower 2)) powerCut where
  subset n a h := ⟨h.1,(RawE0.compare_cnf _ _ h.1 (tower_cnf 2)).mpr
    (((RawE0.compare_cnf _ _ h.1 (powerBound_cnf n)).mp h.2).trans (powerBound_lt_omegaOmega n))⟩
  nested n m h a ha := by
    refine ⟨ha.1,(RawE0.compare_cnf _ _ ha.1 (powerBound_cnf m)).mpr ?_⟩
    apply ((RawE0.compare_cnf _ _ ha.1 (powerBound_cnf n)).mp ha.2).trans_le
    rw [powerBound_value, powerBound_value]
    exact (opow_le_opow_iff_right one_lt_omega0).mpr (by exact_mod_cast h)
  initial n a b ha hb hlt := ⟨ha.1,RawE0.ltb_trans a b (powerBound n) hlt hb.2⟩
  exhaustive a ha := by
    have h := (RawE0.compare_cnf _ _ ha.1 (tower_cnf 2)).mp ha.2
    rw [omegaOmega_value] at h
    obtain ⟨c,hc,ha'⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero isSuccLimit_omega0).mp h
    obtain ⟨n,rfl⟩ := lt_omega0.mp hc
    exact ⟨n,ha.1,(RawE0.compare_cnf _ _ ha.1 (powerBound_cnf n)).mpr
      (by simpa [powerBound_value] using ha')⟩

def omegaOmegaPowerOperation : Capability.Notation.NotationOperation (cutOrder (tower 2))
    (fun a => a.val.value) (fun n : Nat => ω ^ (n : Ordinal.{0})) (fun _ => True) where
  compute n := some ⟨powerBound n,powerBound_cnf n,
    (RawE0.compare_cnf _ _ (powerBound_cnf n) (tower_cnf 2)).mpr (powerBound_lt_omegaOmega n)⟩
  exactDomain _ := ⟨fun _ => trivial,fun _ => rfl⟩
  exactValue n a h := by
    rw [←Option.some.inj h]
    exact powerBound_value n

#print axioms towerValue_strictMono
#print axioms towerValue_cofinal
#print axioms e0TowerExhaustion
#print axioms omegaOmegaAddClosed
#print axioms omegaOmegaAddOperation
#print axioms omegaOmegaExhaustion
#print axioms omegaOmegaPowerOperation
end OrdinalAnalysisAdaptersPAMathlib436
