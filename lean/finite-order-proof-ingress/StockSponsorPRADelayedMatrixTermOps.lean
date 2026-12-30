import StockSponsorPRADelayedMatrixSound

/-!
**Search terms** · EqSubst | primitive recursive Matrix requests | branch frames | counterexample path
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

def call (f : M → M → M → M → M) (w : M) :=
  f (fieldM (F w) 1) (fieldM (F w) 2) (V w) (roof w)
def unaryCall (w : M) := negJob (fieldM (F w) 1) (V w) (roof w)


variable {a₁ b₁ c₁ d₁ : M → M}

theorem rev_term (ha : Term a₁) (hb : Term b₁) :
    Term (fun x => rev (a₁ x) (b₁ x)) := by
  refine binaryTerm rev ?_ ha hb
  have f : Term (F (M:=M)) := by unfold F; pra_matrix
  refine pairTerm (termAt f f) (pairTerm ?_ (pairTerm ?_ (pairTerm ?_ (pairTerm ?_ ?_))))
  · unfold rscope F G; pra_matrix
  · unfold lscope F G; pra_matrix
  · unfold cells F G; pra_matrix
  · unfold nums F G; pra_matrix
  · unfold slots F G; pra_matrix

theorem ext_term (ha : Term a₁) (hb : Term b₁) (hc : Term c₁) (hd : Term d₁) (i : Nat) :
    Term (fun x => extend (a₁ x) (b₁ x) (c₁ x) (d₁ x) (lit i)) := by
  let z := Rep.ofInput (id : View × SortTy × E × Br → _)
  let t := z.first.View_push z.second.first z.second.second.first z.second.second.second (Rep.K i)
  have k := atTerm t.out.pr (pairTerm ha (pairTerm hb (pairTerm hc hd)))
  unfold t z at k
  simp only [extend_eval,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair,Rep_K_M] at k
  exact k

theorem guard_term (ha : Term a₁) (hb : Term b₁) :
    Term (fun x => guard (a₁ x) (b₁ x)) := by
  let z := Rep.ofInput (id : SortTy × E → _)
  have k := atTerm (z.first.E_guard z.second).out.pr (pairTerm ha hb)
  unfold z at k
  simp only [guard_rep,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair] at k
  exact k

theorem plug_term (ha : Term a₁) (hb : Term b₁) :
    Term (fun x => plugM (a₁ x) Z (b₁ x)) := by
  refine binaryTerm (fun y z => plugM y Z z) ?_ ha hb
  unfold plugM F G pairN tri
  pra_matrix

theorem render_term (ha : Term a₁) (hb : Term b₁) :
    Term (fun x => render (a₁ x) (b₁ x)) :=
  atTerm _ (pairTerm ha hb)

omit [Model M] in
theorem neg_term (ha : Term a₁) : Term (fun x => eNegM (a₁ x)) :=
  termAt (a:=eNegM) (by unfold eNegM node1M consN pairN tri; pra_matrix) ha

theorem conj_term (ha : Term a₁) (hb : Term b₁) :
    Term (fun x => eConjM (a₁ x) (b₁ x)) := by
  refine binaryTerm eConjM ?_ ha hb
  unfold eConjM node2M consN pairN tri F G
  pra_matrix

theorem aterm (ha : Term a₁) (hb : Term b₁) :
    Term (fun x => arrM (a₁ x) (b₁ x)) := neg_term (conj_term ha (neg_term hb))

theorem pos_term (ha : Term a₁) (hb : Term b₁) :
    Term (fun x => consN (sPosM (a₁ x)) (b₁ x)) := by
  refine binaryTerm (fun y z => consN (sPosM y) z) ?_ ha hb
  unfold sPosM node1M consN pairN tri F G
  pra_matrix

theorem deny_term (ha : Term a₁) (hb : Term b₁) :
    Term (fun x => consN (sNegM (a₁ x)) (b₁ x)) := by
  refine binaryTerm (fun y z => consN (sNegM y) z) ?_ ha hb
  unfold sNegM node1M consN pairN tri F G
  pra_matrix

omit [Model M] in
theorem v_term : Term (V (M:=M)) := by unfold V F G; pra_matrix
omit [Model M] in
theorem C_term : Term (roof (M:=M)) := by unfold roof G; pra_matrix
omit [Model M] in
theorem fst_term : Term (F (M:=M)) := by unfold F; pra_matrix
omit [Model M] in
theorem l_term : Term (fun w : M => lscope (V w)) := by unfold lscope V F G; pra_matrix
omit [Model M] in
theorem r_term : Term (fun w : M => rscope (V w)) := by unfold rscope V F G; pra_matrix

#print axioms ext_term
#print axioms rev_term
end StockSponsor.PRA.Delayed.Covariance
