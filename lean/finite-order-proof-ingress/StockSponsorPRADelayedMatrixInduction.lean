import StockSponsorPRADelayedMatrixBinders

/-!
**Search terms** · EqSubst | QF Matrix induction | actual signed covariance | two-scope descent
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture.Bridge (PR)
open Aperture.PRA
open Aperture.Code (inc)
open Static (Rep Branch)
open Static.Matrix (rules View)
open StockD4BotRender (entryTag)
open Z3Source (Fm SortTy Tm)
open RichGentzen (E Br Tree)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
variable {X : Type} {u : X → Nat} {v : X → View} {f : X → Fm} {c : X → Br}

open Static (Task Clause Calc)
open StockNatMatrixCov (Cell)
open Static.Matrix (Slot)
open StockIndexedUnifiedPRRawPaintRows (mapVec)

open Numeric (held)
open StockModelOrderedCat (size)
open StockModelEmptyGuardRoster (binary_m)
variable {s : X → SortTy} {a : X → E} {i : X → Nat}

open Numeric (bindScope guard slot guard_rep bind_eval level_val slot_eval)
open Linked (rightF rightT impF applyT rightF_eval rightT_eval impF_eval)
open Closing (proof)

open Numeric
open StockModelSourceGrammar (Parsed)

open Closing (inside check_deny check_affirm check_split check_offer)
open Linked (pairTerm binaryTerm wordTerm secondTerm atTerm Below Covers)

variable {I : M → Prop}

theorem Laws.both (h : Laws I) {a b : M → Prop} (l : Covers (Valid I) F a)
    (r : Covers (Valid I) F b) : Covers (Valid I) F (fun x => a x ∧ b x) :=
  Covers.both (valid_qf h.qf) fst_term l r

theorem small (t v C u : M) (i : Nat) (nz : t ≠ Z) (e : F u = fieldM t i)
    (h : Linked.Below (Valid I) F (job t v C) u) : Valid I u := by
  apply h
  rw [job,fstPair,e]
  exact fieldM_lt_any nz _

theorem Laws.induction (h : Laws I) : ∀ x, Valid I x := by
  have imp := h.both (Linked.single imp_terms.1) (Linked.single imp_terms.2)
  have conj := h.both (Linked.single conj_terms.1) (Linked.single conj_terms.2)
  have disj := h.both (Linked.single disj_terms.1) (Linked.single disj_terms.2)
  have bind := h.both (Linked.single all_term) (Linked.single ex_term)
  refine Covers.induct (valid_qf h.qf) fst_term
    ((h.both (Linked.single unary_term) (h.both imp (h.both conj (h.both disj bind)))).map ?_)
  intro x calls
  obtain ⟨t,v,C,rfl⟩ : ∃ t v C, x = job t v C :=
    ⟨F x,V x,roof x,by unfold job V roof; rw [StockPairRaw.pair_eta,StockPairRaw.pair_eta]⟩
  rw [valid_job]
  intro parse
  have nz : t ≠ Z := fun e => StockModelSourceGrammar.syntax_nonzero .formula
    (by decide) (e ▸ parse)
  obtain ⟨n,⟨il,ir⟩,⟨cl,cr⟩,⟨dl,dr⟩,u,e⟩ := calls
  simp only [unaryCall,call,V,roof,job,fstPair,sndPair] at n il ir cl cr dl dr u e
  cases form_case t parse with
  | bot => exact bot v C parse
  | eq s a b p q => exact h.eq _ _ _ _ _ p q parse
  | mem s a b p q => exact h.mem _ _ _ _ _ p q parse
  | neg f p =>
    rw [fieldM_node1_1] at n
    exact h.negative _ _ _ p (small _ v C _ 1 nz
      (by rw [negJob,job,fstPair,fieldM_node1_1]) n) parse
  | imp f g p q =>
    rw [fieldM_node2_1,fieldM_node2_2] at il ir
    exact h.implication _ _ _ _ p q
      (small _ v C _ 1 nz (by simp only [impLeft,job,fstPair,fieldM_node2_1]) il)
      (small _ v C _ 2 nz (by simp only [impRight,job,fstPair,fieldM_node2_2]) ir) parse
  | conj f g p q =>
    rw [fieldM_node2_1,fieldM_node2_2] at cl cr
    exact h.conjunction _ _ _ _ p q
      (small _ v C _ 1 nz (by simp only [conjLeft,job,fstPair,fieldM_node2_1]) cl)
      (small _ v C _ 2 nz (by simp only [conjRight,job,fstPair,fieldM_node2_2]) cr) parse
  | disj f g p q =>
    rw [fieldM_node2_1,fieldM_node2_2] at dl dr
    exact h.disjunction _ _ _ _ p q
      (small _ v C _ 1 nz (by simp only [disjLeft,job,fstPair,fieldM_node2_1]) dl)
      (small _ v C _ 2 nz (by simp only [disjRight,job,fstPair,fieldM_node2_2]) dr) parse
  | all s f p =>
    rw [fieldM_node2_1,fieldM_node2_2] at u
    exact h.universal _ _ _ _ p
      (small _ v C _ 2 nz (by simp only [allJob,job,fstPair,fieldM_node2_2]) u) parse
  | ex s f p =>
    rw [fieldM_node2_1,fieldM_node2_2] at e
    exact h.existential _ _ _ _ p
      (small _ v C _ 2 nz (by simp only [exJob,job,fstPair,fieldM_node2_2]) e) parse

theorem Laws.checked (h : Laws I) (f v C : M) : Accept I f v C :=
  (valid_job ..).mp (h.induction _)

#print axioms Laws.induction
#print axioms Laws.checked
end StockSponsor.PRA.Delayed.Covariance
