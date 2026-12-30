import StockSponsorPRADelayedMatrixQuant

/-!
**Search terms** · EqSubst | arbitrary stable scope | substitution operands | nested eigenvariable | slot opening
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

/-- Substitution views can store an entire numeral term, including
addition and multiplication, where the source scope has just a name. -/
def StableScope (b : M) := ∀ s i : M, Stable (readName b s i)

theorem fixed_open (v d x : M) (h : Stable x) : Opens v d x x := by
  unfold Opens liftTwice
  simp only [h.2,(h.1.mono (leZ _)).plug,and_self]

theorem open_name_value (s n b p t i : M) (h : StableScope b) (hn : liftSlot n = n) :
    Opens n (depth p) (readName (nest (bindScope s b) p) t i)
      (readName (nest (held s n b) p) t i) := by
  rcases leOrLt (amount t p) i with le|lt
  · obtain ⟨j,rfl⟩ := over _ _ le
    rw [Numeric.outer,Numeric.outer,held]
    by_cases e : s = t
    · subst t
      by_cases z : j = Z
      · rw [z,bind_zero,Numeric.read_head,raise_slot,raise_fixed _ _ hn]
        exact opens_hit _ _ hn
      rw [← pos z,bind_succ,Numeric.read_tail,(h s _).2,raise_fixed _ _ (h s _).2]
      exact fixed_open _ _ _ (h s _)
    rw [bind_ne _ _ _ _ e,read_skip _ _ _ _ _ e,(h t j).2,raise_fixed _ _ (h t j).2]
    exact fixed_open _ _ _ (h t _)
  exact opens_below _ _ _ _ _ _ lt

theorem open_term_value (a s n b p : M) (ok : Parsed .term a) (h : StableScope b) (hn : liftSlot n = n) :
    Opens n (depth p) (term a (nest (bindScope s b) p))
      (term a (nest (held s n b) p)) := by
  rcases term_tag _ ok with tag|tag
  · rw [term_numeric _ _ tag,term_numeric _ _ tag]
    exact transport_num (numOpens _ _) _ _ none (fun i => open_name_value _ _ _ _ _ i h hn) _
  rw [term_set_eval _ _ tag,term_set_eval _ _ tag]
  exact open_name_value _ _ _ _ _ _ h hn

-- Use the same constructor induction as Numeric.eigen_formula with
-- open_term_value supplying the stronger lookup theorem in both atomic rows.
def ValueOpening (b s n a p : M) :=
  plugM n (depth p) (render a (nest (bindScope s b) p)) =
    render a (nest (held s n b) p)

theorem open_nested_value (a b p s n : M) (ok : Parsed .formula a)
    (h : StableScope b) (hn : liftSlot n = n) : ValueOpening b s n a p := by
  refine form_induct (ValueOpening b s n) ?_ ?_ a p ok
  · unfold ValueOpening depth plugM render nest foldrM F G pairN tri
    pra_matrix
  intro u r parse l m
  unfold ValueOpening at l m ⊢
  cases form_case u parse with
  | bot =>
    rw [render_bottom,render_bottom,plug_bot]
  | eq t x y px py =>
    rw [render_equal,render_equal]
    exact (open_term_value _ _ _ _ _ px h hn).equal (open_term_value _ _ _ _ _ py h hn) _
  | mem t x y px py =>
    rw [render_mem,render_mem,plug_ap,
        (open_term_value _ s n b r px h hn).1,(open_term_value _ s n b r py h hn).1]
  | neg x px =>
    rw [fieldM_node1_1] at l
    rw [render_neg,render_neg,plug_neg,l px]
  | imp x y px py =>
    rw [fieldM_node2_1] at l
    rw [fieldM_node2_2,same_path _ (by decide)] at m
    rw [render_imp,render_imp,plug_arr,l px,m py]
  | conj x y px py =>
    rw [fieldM_node2_1] at l
    rw [fieldM_node2_2,same_path _ (by decide)] at m
    rw [render_and,render_and,plug_conj,l px,m py]
  | disj x y px py =>
    rw [fieldM_node2_1] at l
    rw [fieldM_node2_2,same_path _ (by decide)] at m
    rw [render_or,render_or,plug_disj,l px,m py]
  | all t x px =>
    rw [fieldM_node2_2,more_path _ (by decide)] at m
    have sub := m px
    rw [depth,lenPR_cons,nest_cons,nest_cons] at sub
    rw [render_forall,render_forall,plug_all,plug_arr,
        plug_guard_below,depth,sub]
  | ex t x px =>
    rw [fieldM_node2_2,more_path _ (by decide)] at m
    have sub := m px
    rw [depth,lenPR_cons,nest_cons,nest_cons] at sub
    rw [render_exists,render_exists,plug_neg,plug_all,plug_neg,plug_conj,
        plug_guard_below,depth,sub]


theorem open_stable_value (a b s n : M) (ok : Parsed .formula a) (h : StableScope b) (hn : liftSlot n = n) :
    plugM n Z (render a (bindScope s b)) = render a (held s n b) := by
  have q := open_nested_value a b Z s n ok h hn
  unfold ValueOpening at q
  rw [depth,lenPR_Z,nest_empty,nest_empty] at q
  exact q


theorem open_name (s n b p t i : M) (h : StableScope b) :
    Opens (ePM s n) (depth p) (readName (nest (bindScope s b) p) t i)
      (readName (nest (held s (ePM s n) b) p) t i) :=
  open_name_value s _ b p t i h (lift_p s n)

theorem open_term (a s n b p : M) (ok : Parsed .term a) (h : StableScope b) :
    Opens (ePM s n) (depth p) (term a (nest (bindScope s b) p))
      (term a (nest (held s (ePM s n) b) p)) :=
  open_term_value a s _ b p ok h (lift_p s n)

theorem open_nested (a b p s n : M) (ok : Parsed .formula a)
    (h : StableScope b) : EigenOpening b s n a p :=
  open_nested_value a b p s _ ok h (lift_p s n)

theorem open_stable (a b s n : M) (ok : Parsed .formula a) (h : StableScope b) :
    plugM (ePM s n) Z (render a (bindScope s b)) = render a (held s (ePM s n) b) :=
  open_stable_value a b s _ ok h (lift_p s n)

#print axioms open_stable_value
#print axioms open_name
#print axioms open_stable
end StockSponsor.PRA.Delayed.Covariance
