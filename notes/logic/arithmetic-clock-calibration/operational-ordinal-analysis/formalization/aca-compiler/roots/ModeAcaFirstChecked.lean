import ModeAcaFirstCompiler
import ModeAcaRecipeComplete

/-! A runnable finite-fragment checker and independent prenex-source criterion. -/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 5000000
namespace Subclock.FiniteType.Extract
open Subclock.Deduction Subclock.Deduction.Aca Z3Source
open Aperture.Bridge (PR)

def firstGateFlag (l : Nat) : (n r : Nat) → Pf → Bool
  | n,r,.cut a p q => Subclock.arith a && firstGateFlag l n r p && firstGateFlag l n r q
  | n,r,.impL p q | n,r,.andR p q | n,r,.orL p q => firstGateFlag l n r p && firstGateFlag l n r q
  | n,r,.wkL _ p | n,r,.wkR _ p | n,r,.ctrL p | n,r,.ctrR p | n,r,.unfocusL _ p | n,r,.unfocusR _ p |
    n,r,.negL p | n,r,.negR p | n,r,.impR p | n,r,.andL1 _ p | n,r,.andL2 _ p | n,r,.orR1 _ p | n,r,.orR2 _ p |
    n,r,.allL .nat _ _ p | n,r,.exR .nat _ _ p => firstGateFlag l n r p
  | n,r,.allR .nat _ _ p | n,r,.exL .nat _ _ p => firstGateFlag l (n+1) r p
  | n,r,.ind a => Subclock.arith a && decide (recipeLevel (decoded (n:=n+1) (r:=r) a)≤l)
  | _,_,.eqSubst .nat _ _ a => Subclock.arith a
  | _,_,.eqRefl .nat _ | _,_,.id _ | _,_,.botL | _,_,.pa _ => true
  | _,_,_ => false

theorem firstGateFlag_spec (l n r : Nat) (p : Pf) :
    firstGateFlag l n r p=true ↔ FirstOrderGate l n r p := by
  induction p generalizing n r <;>
    try simp [firstGateFlag, FirstOrderGate, Bool.and_eq_true, and_assoc, *]
  all_goals cases ‹SortTy› <;> simp [firstGateFlag, FirstOrderGate, *]

def compileFirstOrderChecked (l : Nat) (p : PR 2) (pf : Pf) : Option (Reader (some l) p) :=
  if hg : firstGateFlag l 0 2 pf then
    if hs : infer [0,2] pf=some (firstOrderSentence p) then
      some (compileFirstOrder l p pf ⟨(firstGateFlag_spec _ _ _ _).mp hg,hs⟩)
    else none
  else none

theorem compileFirstOrderChecked_spec (l : Nat) (p : PR 2) (pf : Pf) :
    (compileFirstOrderChecked l p pf).isSome=true ↔ FirstOrderInput l p pf := by
  unfold compileFirstOrderChecked FirstOrderInput
  split <;> rename_i h
  · have hg := (firstGateFlag_spec l 0 2 pf).mp h
    split <;> simp_all
  · have hg : ¬ FirstOrderGate l 0 2 pf := fun z => h ((firstGateFlag_spec l 0 2 pf).mpr z)
    simp [hg]

def PrenexGate (l : Nat) : (n r : Nat) → Pf → Prop
  | n,r,.cut a p q => Subclock.arith a=true ∧ PrenexGate l n r p ∧ PrenexGate l n r q
  | n,r,.impL p q | n,r,.andR p q | n,r,.orL p q => PrenexGate l n r p ∧ PrenexGate l n r q
  | n,r,.wkL _ p | n,r,.wkR _ p | n,r,.ctrL p | n,r,.ctrR p | n,r,.unfocusL _ p | n,r,.unfocusR _ p |
    n,r,.negL p | n,r,.negR p | n,r,.impR p | n,r,.andL1 _ p | n,r,.andL2 _ p | n,r,.orR1 _ p | n,r,.orR2 _ p |
    n,r,.allL .nat _ _ p | n,r,.exR .nat _ _ p => PrenexGate l n r p
  | n,r,.allR .nat _ _ p | n,r,.exL .nat _ _ p => PrenexGate l (n+1) r p
  | n,r,.ind a => Subclock.arith a=true ∧ (∃ j s, Nonempty (Alternating (decoded (n:=n+1) (r:=r) a) j s) ∧ j-1≤l)
  | n,r,.eqSubst .nat _ _ a => Subclock.arith a=true
  | _,_,.eqRefl .nat _ | _,_,.id _ | _,_,.botL | _,_,.pa _ => True
  | _,_,_ => False


theorem prenexGate_admitted (l n r : Nat) (p : Pf) (h : PrenexGate l n r p) :
    FirstOrderGate l n r p := by
  induction p generalizing n r <;>
    try simp_all [PrenexGate,FirstOrderGate]
  all_goals try cases ‹SortTy› <;> simp_all [PrenexGate,FirstOrderGate]
  obtain ⟨j,hs,hj⟩ := h.2
  rcases hs with ⟨⟨q⟩⟩|⟨⟨q⟩⟩ <;> have e := recipeLevel_prefix q <;> omega

theorem compilePrenexSource (l : Nat) (p : PR 2) (pf : Pf)
    (h : PrenexGate l 0 2 pf) (hs : infer [0,2] pf = some (firstOrderSentence p)) :
    (compileFirstOrderChecked l p pf).isSome=true :=
  (compileFirstOrderChecked_spec l p pf).mpr ⟨prenexGate_admitted l 0 2 pf h,hs⟩

def PackedGate (l : Nat) : (n r : Nat) → Pf → Prop
  | n,r,.cut a p q => Subclock.arith a=true ∧ PackedGate l n r p ∧ PackedGate l n r q
  | n,r,.impL p q | n,r,.andR p q | n,r,.orL p q => PackedGate l n r p ∧ PackedGate l n r q
  | n,r,.wkL _ p | n,r,.wkR _ p | n,r,.ctrL p | n,r,.ctrR p | n,r,.unfocusL _ p | n,r,.unfocusR _ p |
    n,r,.negL p | n,r,.negR p | n,r,.impR p | n,r,.andL1 _ p | n,r,.andL2 _ p | n,r,.orR1 _ p | n,r,.orR2 _ p |
    n,r,.allL .nat _ _ p | n,r,.exR .nat _ _ p => PackedGate l n r p
  | n,r,.allR .nat _ _ p | n,r,.exL .nat _ _ p => PackedGate l (n+1) r p
  | n,r,.ind a => Subclock.arith a=true ∧ (∃ j s, Nonempty (PackedPrefix (decoded (n:=n+1) (r:=r) a) j s) ∧ j≤l)
  | n,r,.eqSubst .nat _ _ a => Subclock.arith a=true
  | _,_,.eqRefl .nat _ | _,_,.id _ | _,_,.botL | _,_,.pa _ => True
  | _,_,_ => False


theorem packedGate_admitted (l n r : Nat) (p : Pf) (h : PackedGate l n r p) :
    FirstOrderGate l n r p := by
  induction p generalizing n r <;>
    try simp_all [PackedGate,FirstOrderGate]
  all_goals try cases ‹SortTy› <;> simp_all [PackedGate,FirstOrderGate]
  obtain ⟨j,hs,hj⟩ := h.2
  rcases hs with ⟨⟨q⟩⟩|⟨⟨q⟩⟩ <;> have e := recipeLevel_packed q <;> omega

theorem compilePackedSource (l : Nat) (p : PR 2) (pf : Pf)
    (h : PackedGate l 0 2 pf) (hs : infer [0,2] pf = some (firstOrderSentence p)) :
    (compileFirstOrderChecked l p pf).isSome=true :=
  (compileFirstOrderChecked_spec l p pf).mpr ⟨packedGate_admitted l 0 2 pf h,hs⟩

#print axioms compilePackedSource
#print axioms prenexGate_admitted
#print axioms compilePrenexSource
#print axioms compileFirstOrderChecked_spec
end Subclock.FiniteType.Extract
