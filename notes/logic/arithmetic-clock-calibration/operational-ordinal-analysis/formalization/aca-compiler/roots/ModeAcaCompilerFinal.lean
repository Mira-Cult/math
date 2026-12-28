import ModeAcaExecutable
import ModeAcaFirstChecked

/-! User-facing checked endpoints. The ACA reader reports a finite
cap calculated from the proof; the arithmetic fragment takes its
prescribed cap as an input. Neither accepts a user-supplied
interpretation or quotation. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Subclock.FiniteType.Extract
open Subclock.Deduction.Aca
open Z3Source
open Aperture.Bridge (PR)

abbrev FiniteReader (p : PR 2) := (l : Nat) × Reader (some l) p

def compileACAComputedChecked (p : PR 2) (pf : Pf) : Option (FiniteReader p) :=
  if h : ACAInput p pf then some (compileACARecipeComputed p pf h) else none

theorem compileACAComputedChecked_spec (p : PR 2) (pf : Pf) :
    (compileACAComputedChecked p pf).isSome=true ↔ ACAInput p pf := by
  by_cases h : ACAInput p pf <;> simp [compileACAComputedChecked,h]

theorem compileACAComputedChecked_bound {p : PR 2} {pf : Pf} {out : FiniteReader p}
    (_h : compileACAComputedChecked p pf=some out) : out.2.height≤out.1 :=
  Reader.bound out.2

def compilePacked (l : Nat) (p : PR 2) (pf : Pf)
    (h : PackedGate l 0 2 pf) (hs : infer [0,2] pf=some (firstOrderSentence p)) :
    Reader (some l) p :=
  compileFirstOrder l p pf ⟨packedGate_admitted l 0 2 pf h,hs⟩

theorem compilePacked_bound (l : Nat) (p : PR 2) (pf : Pf)
    (h : PackedGate l 0 2 pf) (hs : infer [0,2] pf=some (firstOrderSentence p)) :
    (compilePacked l p pf h hs).height≤l :=
  Reader.bound _

open Subclock.Deduction

def packedFormulaFlag {n r : Nat} (l : Nat) (a : Formula n r) : Bool :=
  match PackedParse.decode a with
  | none => false
  | some q => decide (q.1≤l)

theorem packedFormulaFlag_spec {n r : Nat} (l : Nat) (a : Formula n r) :
    packedFormulaFlag l a=true ↔ ∃ j s, Nonempty (PackedPrefix a j s) ∧ j≤l := by
  constructor
  · intro h
    cases e : PackedParse.decode a with
    | none => simp [packedFormulaFlag,e] at h
    | some q =>
      have hq : q.1≤l := by simpa [packedFormulaFlag,e] using h
      exact ⟨q.1,q.2.1,⟨q.2.2⟩,hq⟩
  · rintro ⟨j,s,⟨p⟩,h⟩
    obtain ⟨q,hq,h'⟩ := PackedParse.decode_complete p
    have hq' : q.1≤l := Nat.le_trans h' h
    simp [packedFormulaFlag,hq,hq']

def packedGateFlag (l : Nat) : (n r : Nat) → Pf → Bool
  | n,r,.cut a p q => Subclock.arith a && packedGateFlag l n r p && packedGateFlag l n r q
  | n,r,.impL p q | n,r,.andR p q | n,r,.orL p q => packedGateFlag l n r p && packedGateFlag l n r q
  | n,r,.wkL _ p | n,r,.wkR _ p | n,r,.ctrL p | n,r,.ctrR p | n,r,.unfocusL _ p | n,r,.unfocusR _ p |
    n,r,.negL p | n,r,.negR p | n,r,.impR p | n,r,.andL1 _ p | n,r,.andL2 _ p | n,r,.orR1 _ p | n,r,.orR2 _ p |
    n,r,.allL .nat _ _ p | n,r,.exR .nat _ _ p => packedGateFlag l n r p
  | n,r,.allR .nat _ _ p | n,r,.exL .nat _ _ p => packedGateFlag l (n+1) r p
  | n,r,.ind a => Subclock.arith a && packedFormulaFlag l (decoded (n:=n+1) (r:=r) a)
  | _,_,.eqSubst .nat _ _ a => Subclock.arith a
  | _,_,.eqRefl .nat _ | _,_,.id _ | _,_,.botL | _,_,.pa _ => true
  | _,_,_ => false

theorem packedGateFlag_spec (l n r : Nat) (p : Pf) :
    packedGateFlag l n r p=true ↔ PackedGate l n r p := by
  induction p generalizing n r <;>
    try simp [packedGateFlag, PackedGate, Bool.and_eq_true, and_assoc, packedFormulaFlag_spec, *]
  all_goals cases ‹SortTy› <;> simp [packedGateFlag, PackedGate, *]

def compilePackedChecked (l : Nat) (p : PR 2) (pf : Pf) : Option (Reader (some l) p) :=
  if hg : packedGateFlag l 0 2 pf then
    if hs : infer [0,2] pf=some (firstOrderSentence p) then
      some (compilePacked l p pf ((packedGateFlag_spec ..).mp hg) hs)
    else none
  else none

theorem compilePackedChecked_spec (l : Nat) (p : PR 2) (pf : Pf) :
    (compilePackedChecked l p pf).isSome=true ↔
      PackedGate l 0 2 pf ∧ infer [0,2] pf=some (firstOrderSentence p) := by
  unfold compilePackedChecked
  split <;> rename_i h
  · have hg := (packedGateFlag_spec l 0 2 pf).mp h
    split <;> simp_all
  · have hg : ¬ PackedGate l 0 2 pf := fun z => h ((packedGateFlag_spec l 0 2 pf).mpr z)
    simp [hg]

#print axioms compilePackedChecked_spec
#print axioms compileACAComputedChecked_spec
#print axioms compileACAComputedChecked_bound
#print axioms compilePacked
#print axioms compilePacked_bound
end Subclock.FiniteType.Extract
