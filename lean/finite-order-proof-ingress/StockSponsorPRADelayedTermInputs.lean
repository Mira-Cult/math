import StockSponsorPRADelayedGauges
import StockSponsorPRAAnchoredLineMembership

/-!
**Search terms** · natStep | induction anchor | scoped numeral depth | linked descriptor admission
-/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsor.PRA.Delayed.Linked
open Aperture.Bridge (PR)
open Aperture.Code (one two pair)
open Aperture.PRA
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000


open StockIndexedSourcePRScope (natPR natStep testTag)
open StockIndexedUnifiedPRTable (tablePR)
open StockD4NominalSourceLegal (nominalScope)
open StockWordFields (nth)
open Witness (frameAt tagOf)
open Numeric (nextNum addNum mulNum argPair readName)
open StockModelEmptyGuardRoster (binary_m)
open Static (Rep code)
open Static.Numerals (Term)
open StockD4OldRootSigned (cons_lit named_lit)
open StockD4RootRoof (named)
variable {D : M} {P : M → Prop}

theorem depth_rec (x : M) (nz : x ≠ Z) :
    let l := at1 natPR (fieldM x 1)
    let r := at1 natPR (fieldM x 2)
    let k := fieldM x 0
    at1 natPR x = if k = lit 0 then S (fieldM x 1) else if k = lit 1 then Z
      else if k = lit 2 then l else maxM l r := by
  intro l r k
  rw [natPR,appendPR_eq]
  let g := push x (push (at1 (tablePR natStep) x) Fin.elim0)
  have g0 : g 0 = x := rfl
  have g1 : g 1 = at1 (tablePR natStep) x := rfl
  change eval natStep g = _
  simp only [natStep,testTag,StockLegacyInitGate.equalEval,Numeric.source_tag,
    Numeric.source_field,priorE,bigE,incE,Equations.proj,Equations.zero,g0,g1,
    StockWordFields.const_model]
  rw [priorM_tableM _ (fieldM_lt_any nz 1),priorM_tableM _ (fieldM_lt_any nz 2)]
  rfl

theorem Terms.input (h : Terms D P) (i b : M) (nom : at1 nominalScope b = O)
    (mem : memM (sPosM (Numeric.isNat (readName b Z i))) D = O) : P (at2 variablePR i b) := by
  rw [variable_val,h]
  refine ⟨Equations.nz _,?_⟩
  dsimp only [termRow]
  rw [fieldM_node3_1,fieldM_node3_0,fieldM_node3_2]
  exact ⟨(Numeric.stable_name b _ _ nom).1,Or.inl ⟨rfl,.inl rfl,mem⟩⟩

theorem Terms.zero (h : Terms D P) : P (lit (code Term.zero)) := by
  have e : node1M 1 (eZeroM : M) = lit (code Term.zero) := by
    change consN (lit 1) (consN (named RichGentzen.E.zero) (lit 0)) = _
    rw [named_lit,cons_lit,cons_lit]; rfl
  rw [← e,h]
  refine ⟨Equations.nz _,?_⟩
  dsimp only [termRow]
  rw [fieldM_node1_0,fieldM_node1_1]
  exact ⟨Numeric.stable_zero.1,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩

theorem Terms.next (h : Terms D P) {x : M} (v : P x) : P (at1 nextNum x) := by
  unfold nextNum Rep.Term_succ
  rw [args2_M,Rep_E_succ_M,Rep.Term_value,Rep_extract_M,Rep_ofInput_M,h]
  refine ⟨Equations.nz _,?_⟩
  dsimp only [termRow]
  rw [fieldM_node2_0,fieldM_node2_1,fieldM_node2_2]
  exact ⟨(h.safe v).succ,Or.inr (Or.inr (Or.inl ⟨rfl,rfl,v⟩))⟩

theorem Terms.add (h : Terms D P) {x y : M} (v : P x) (u : P y) :
    P (at2 addNum x y) := by
  unfold addNum Rep.Term_add argPair
  rw [binary_m,args3_M,Rep_E_add_M,Rep.Term_value,Rep.Term_value,Rep_extract_M,
    Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair,h]
  refine ⟨Equations.nz _,?_⟩
  dsimp only [termRow]
  rw [fieldM_node3_0,fieldM_node3_1,fieldM_node3_2,fieldM_node3_3]
  exact ⟨(h.safe v).add (h.safe u),Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,v,u⟩)))⟩

theorem Terms.mul (h : Terms D P) {x y : M} (v : P x) (u : P y) :
    P (at2 mulNum x y) := by
  unfold mulNum Rep.Term_mul argPair
  rw [binary_m,args3_M,Rep_E_mul_M,Rep.Term_value,Rep.Term_value,Rep_extract_M,
    Rep_extract_M,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair,h]
  refine ⟨Equations.nz _,?_⟩
  dsimp only [termRow]
  rw [fieldM_node3_0,fieldM_node3_1,fieldM_node3_2,fieldM_node3_3]
  exact ⟨(h.safe v).mul (h.safe u),Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,v,u⟩)))⟩

theorem Terms.described (h : Terms D P) (hp : QF P) (b m : M) (nom : at1 nominalScope b = O)
    (mem : ∀ i, i <ₚ m → memM (sPosM (Numeric.isNat (readName b Z i))) D = O) :
    ∀ x, at1 natPR x ≤ₚ m → P (at2 descriptor x b) := by
  apply strongQF
  · exact QF.imp (by unfold LEq; pra_matrix) (qfAt hp (by pra_matrix))
  intro x ih le
  by_cases nz : x = Z
  · rw [nz,descriptor,empty]
    rw [Key.depth_var x (by rw [nz,fieldM_Z,lit_zero]),nz,fieldM_Z] at le
    exact h.input _ _ nom (mem _ le)
  have left := ih _ (fieldM_lt_any nz 1)
  have right := ih _ (fieldM_lt_any nz 2)
  rw [depth_rec _ nz] at le
  unfold descriptor Numeric.describePR at left right ⊢
  rw [Numeric.step_eq _ _ _ _ _ _ _ nz]
  split
  · rename_i e; rw [ite_eq_left e] at le
    exact h.input _ _ nom (mem _ le)
  rename_i e
  rw [ite_eq_right e] at le
  split
  · exact h.zero
  rename_i f
  rw [ite_eq_right f] at le
  split
  · rename_i g; rw [ite_eq_left g] at le
    exact h.next (left le)
  rename_i g
  rw [ite_eq_right g,maxM_le_iff] at le
  split
  · exact h.add (left le.1) (right le.2)
  exact h.mul (left le.1) (right le.2)

theorem original_term (ex : Bool) (p c b : M) (src : Source (tagOf ex) p c b)
    (s : nth p 1 = Z) (k : fieldM (nth p 3) 0 = lit 0)
    (hp : QF P) (h : Terms (frameAt ex p c b) P) :
    P (at2 descriptor (fieldM (nth p 3) 1) b) := by
  have typed := (Witness.ready ex p c b src).typed
  rw [s] at typed
  obtain ⟨fit,depth⟩ := Key.limits _ _ _ typed
  rw [Key.need,ite_eq_left k] at depth
  refine h.described hp b (valAtM Z c) src.2.2.2.2 ?_ _ depth
  intro i lt
  obtain ⟨bound,read⟩ := Roster.guard_hit p c b Z i ⟨fit,lt⟩
  obtain ⟨j,e⟩ := Key.guard_segment ex p c b src _ bound
  have hit := Anchored.original_membership j
  rw [e,read,Numeric.guard,condZ] at hit
  exact hit

#print axioms Terms.described
#print axioms original_term
end StockSponsor.PRA.Delayed.Linked
