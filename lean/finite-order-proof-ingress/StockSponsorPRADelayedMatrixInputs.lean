import StockSponsorPRADelayedMatrixPreserve
/-!
**Search terms** · EqSubst | QF invariant | typed atom | de Bruijn indices | EqSubst matrix lookup
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture.PRA
open StockD4NominalSourceLegal (nominalScope cons_iff)
open StockModelOrderedCat (size size_cons size_zero)
open StockPairRaw (cons_eta)
open Numeric
variable {M : Type} [Ops M] [Model M]

open Aperture.Bridge (PR)
open StockIndexedSourcePRScope (formPR formStep natPR termPR testTag compareCoord)
open StockIndexedSourcePRWell (wfPR depthTest depthTestStep)
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
open StockLegacyInitGate (equalEval)
open StockWordFields (const_model)
open StockStackGo (lit_eq)
attribute [local instance] Classical.propDecidable

open Linked (Keeps keeps_self)
variable {R : M → M → M → M → Prop}

def Input (R : M → M → M → M → Prop) (v C s a : M) :=
  Numeric.level a = s ∧ ∀ i, i <ₚ tmcoord a (S (S s)) → R v C s i

theorem tm_eq (a m : M) :
    tmcoord a m = if m = Z then O else if m = O then S (Numeric.level a)
      else if m = S (S (Numeric.level a)) then
        if fieldM a 0 = lit 0 then at1 natPR (fieldM a 1) else S (fieldM a 2)
      else Z := by
  unfold tmcoord at2 termPR
  simp only [equalEval,level_eval,incE,Equations.zero,testTag,source_tag,source_field,
    oneE,Equations.proj,const_model]
  rfl

theorem double_ne (t : M) : S (S t) ≠ O :=
  fun k => Equations.nz _ (Equations.inj _ _ k)

theorem input_depth (a s : M) (h : Numeric.level a = s) :
    tmcoord a (S (S s)) = if fieldM a 0 = lit 0 then at1 natPR (fieldM a 1) else S (fieldM a 2) := by
  rw [tm_eq,ite_eq_right (Equations.nz _),ite_eq_right (double_ne _),h,ite_eq_left rfl]

theorem Input.number {v C n : M} (h : Input R v C Z (node1M 0 n)) :
    ∀ i, i <ₚ at1 natPR n → R v C Z i := by
  have d := h.2
  rw [input_depth _ _ h.1,fieldM_node1_0,ite_eq_left rfl,fieldM_node1_1] at d
  exact d

theorem Input.variable {v C s i : M} (h : Input R v C (S s) (node2M 1 s i)) :
    R v C (S s) i := by
  apply h.2
  rw [input_depth _ _ h.1,fieldM_node2_0,lit_one,lit_zero,ite_eq_right oneNeZero,fieldM_node2_2]
  exact leR _

theorem atom_inputs {v C s l r f a b : M}
    (eq : ∀ m, coord f m = way s l r a b m)
    (h : Supply R f v C) : Input R v C l a ∧ Input R v C r b := by
  have tags := h.1
  rw [tagged,eq,way,condZ] at tags
  split at tags
  case isFalse => exact False.elim (tags rfl)
  split at tags
  case isFalse => exact False.elim (tags rfl)
  rename_i hl hr
  have w : width f = maxM (S s) (maxM (tmcoord a O) (tmcoord b O)) := by
    rw [width,eq,way,condNZ oneNeZero,ite_eq_left rfl]
  have top (u : M) : tmcoord u O = S (Numeric.level u) := by
    rw [tm_eq,ite_eq_right oneNeZero,ite_eq_left rfl]
  rw [top,top,hl,hr] at w
  have d (t : M) : need f t = maxM (tmcoord a (S (S t))) (tmcoord b (S (S t))) := by
    rw [need,eq,way,condS,ite_eq_right (double_ne _)]
  refine ⟨⟨hl,fun i hi => h.2 _ ?_ i ?_⟩,hr,fun i hi => h.2 _ ?_ i ?_⟩
  · rw [w]; exact leTrans (le_maxM_left ..) (le_maxM_right ..)
  · rw [d]; exact leTrans hi (le_maxM_left ..)
  · rw [w]; exact leTrans (le_maxM_right ..) (le_maxM_right ..)
  · rw [d]; exact leTrans hi (le_maxM_right ..)

theorem equality_inputs {v C s a b : M} (h : Supply R (node3M 1 s a b) v C) :
    Input R v C s a ∧ Input R v C s b := by
  refine atom_inputs (s:=s) ?_ h
  intro m
  rw [coord_rec (node3M 1 s a b) m (Equations.nz _)]
  simp (config := {decide:=true}) only [fieldM_node3_0,fieldM_node3_1,fieldM_node3_2,
    fieldM_node3_3,lit_eq,ite_true,ite_false]

theorem member_inputs {v C s a b : M} (h : Supply R (node3M 2 s a b) v C) :
    Input R v C s a ∧ Input R v C (S s) b := by
  refine atom_inputs (s:=S s) ?_ h
  intro m
  rw [coord_rec (node3M 2 s a b) m (Equations.nz _)]
  simp (config := {decide:=true}) only [fieldM_node3_0,fieldM_node3_1,fieldM_node3_2,
    fieldM_node3_3,lit_eq,ite_true,ite_false]

open StockModelSourceGrammar (Parsed)

theorem Input.digit {v C a : M} (h : Input R v C Z a) (p : Parsed .term a) :
    ∃ n, a = node1M 0 n ∧ Parsed .numeral n ∧
      ∀ i, i <ₚ at1 natPR n → R v C Z i := by
  rcases SetRefl.term_payload _ p with ⟨n,rfl,q⟩|⟨s,i,rfl⟩
  · exact ⟨n,rfl,q,h.number⟩
  have e := h.1
  rw [level_eq,fieldM_node2_0,lit_zero,lit_one,ite_eq_right oneNeZero] at e
  exact False.elim (Equations.nz _ e)

theorem Input.index {v C s a : M} (h : Input R v C (S s) a) (p : Parsed .term a) :
    ∃ i, a = node2M 1 s i ∧ R v C (S s) i := by
  have e := h.1
  rw [level_eq] at e
  rcases SetRefl.term_payload _ p with ⟨n,rfl,_⟩|⟨t,i,rfl⟩
  · rw [fieldM_node1_0,ite_eq_left rfl] at e
    exact False.elim (Equations.nz _ e.symm)
  rw [fieldM_node2_0,lit_zero,lit_one,ite_eq_right oneNeZero,fieldM_node2_1] at e
  have same := Equations.inj _ _ e
  subst t
  exact ⟨i,rfl,h.variable⟩

#print axioms equality_inputs
#print axioms member_inputs
#print axioms Input.digit
#print axioms Input.index
end StockSponsor.PRA.Delayed.Covariance
