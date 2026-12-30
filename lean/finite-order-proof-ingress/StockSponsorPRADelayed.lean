import StockSponsorPRAAnchoredD4
import StockSponsorPRAAnchoredArithmetic
import StockD4CodeIntro

/-!
**Search terms** · delayed substitution | scoped occurrence | original source plan |
unreserved guard tail | pending proof | provider tree | renaming composition | arbitrary PRA model

Keep the original instruction and frame immutable. The runtime receives
one instruction at a time under a closed renaming. The terminal provider
stores a checked tree, whose reserve is already in the original plan.
A pinned guard uses a checked subtree directly after its two explicit reads.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair)
open Aperture.PRA
open Aperture.PRA.StockWordFields (push_model tail_model)
open Aperture.PRA.StockPairRaw (cons_eta)
open StockD4CodeHeader (frame instr plan mk okPR and_eval eq_eval)
open StockD4CodeBasic (header sel f p)
open StockD4CodeSigned (vals fields sel_eval)
open StockD4CodeMux (mux chosen select)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockIndexedUnifiedPRRawPaint (paintPR)
open StockIndexedUnifiedPRRawRoles (big)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]

def provider : PR 2 :=
  pAnd (two treeCheckPR (sel 1) f)
    (pEq p (pNode1 7 (one fromTreePR (pair (sel 1) f))))

def subtree : PR 2 :=
  pAnd (two treeCheckPR (sel 1) f)
    (pEq p (one fromTreePR (pair (sel 1) f)))

def table : List (Nat × PR 2) :=
  (15, provider) :: (16, subtree) :: (StockD4CodeMux.branches termOkPR
    StockD4CodeArithmetic.clash StockD4CodeArithmetic.impossible).map
      (fun z => if z.1 = 4 then (4, StockD4CodeQuant.family freshOkPR) else z)

def testStep : PR 2 := pAnd header (mux table)
def baseOk : PR 2 := okPR testStep

theorem provider_eval (w : M) :
    eval provider (vals testStep w) = O ↔
      treeCheckM (fieldM (instr w) 1) (frame w) = O ∧
      plan w = planReserveM (fromTreeM (fieldM (instr w) 1) (frame w)) := by
  rw [provider, and_eval, eq_eval]
  simp only [twoE, oneE, pairE, sel_eval, (fields testStep w).2.1,
    (fields testStep w).2.2.1, pNode1E]
  rfl

theorem subtree_eval (w : M) :
    eval subtree (vals testStep w) = O ↔
      treeCheckM (fieldM (instr w) 1) (frame w) = O ∧
      plan w = fromTreeM (fieldM (instr w) 1) (frame w) := by
  rw [subtree, and_eval, eq_eval]
  simp only [twoE, oneE, pairE, sel_eval, (fields testStep w).2.1,
    (fields testStep w).2.2.1]
  rfl

theorem base_iff (w D : M) :
    at2 baseOk w D = O ↔ frame w = D ∧ eval header (vals testStep w) = O ∧
      eval (mux table) (vals testStep w) = O := by
  rw [baseOk, StockD4CodeHeader.ok_eval, StockActualTable.result_at]
  change _ ∧ eval (pAnd header (mux table)) (vals testStep w) = O ↔ _
  rw [and_eval]

theorem base_nz {w D : M} (hw : at2 baseOk w D = O) : plan w ≠ Z := by
  rw [← StockD4CodeHeader.plan_eval]
  exact StockD4CodePlanNonzero.plan_nz (mux table) w D hw

theorem base_intro {D b i : M} (nz : b ≠ Z)
    (pass : eval (mux table) (vals testStep (mk D b i)) = O) :
    at2 baseOk (mk D b i) D = O :=
  (base_iff ..).mpr ⟨StockD4CodeHeader.frame_mk .., StockD4CodeIntro.header_here _ _ _ _ nz, pass⟩

theorem tree_intro {t D : M} (ok : treeCheckM t D = O) :
    at2 baseOk (mk D (planReserveM (fromTreeM t D)) (node1M 15 t)) D = O := by
  apply base_intro (planReserveM_nz _)
  rw [chosen, StockD4CodeHeader.instr_mk, fieldM_node1_0]
  simp only [table, StockD4CodeMux.select, ite_true]
  apply (provider_eval _).mpr
  rw [StockD4CodeHeader.instr_mk, fieldM_node1_1, StockD4CodeHeader.frame_mk,
    StockD4CodeHeader.plan_mk]
  exact ⟨ok,rfl⟩

theorem subtree_intro {t D : M} (ok : treeCheckM t D = O) :
    at2 baseOk (mk D (fromTreeM t D) (node1M 16 t)) D = O := by
  apply base_intro (fromTreeM_ne_zero ok)
  rw [chosen, StockD4CodeHeader.instr_mk, fieldM_node1_0]
  simp [table, StockD4CodeMux.select, lit_eq_iff]
  apply (subtree_eval _).mpr
  rw [StockD4CodeHeader.instr_mk, fieldM_node1_1, StockD4CodeHeader.frame_mk,
    StockD4CodeHeader.plan_mk]
  exact ⟨ok,rfl⟩

#print axioms subtree_intro

def wrap (w ρ : M) := node2M 3 w ρ

def check : PR 2 :=
  let x := PR.proj 0
  let w := field x 1
  let ρ := field x 2
  let D := field w 1
  matchTag x 3 (pAnd (pEq x (pNode2 3 w ρ)) (pAnd (two baseOk w D)
    (pAnd (one closedRenPR ρ) (pEq (two paintBrPR D ρ) (.proj 1))))) treeCodeOkPR

def price : PR 1 :=
  let c := PR.proj 0
  matchTag c 3 (field (field c 1) 2) treeCodePlanPR

def specialize : PR 2 :=
  let c := PR.proj 0
  let σ := one StockD4CodeHeader.initialRenPR (.proj 1)
  matchTag c 3 (pNode2 3 (field c 1) (two compRenPR σ (field c 2))) treeCodeSpecPR

theorem tree_tag {x D : M} (h : at2 treeCodeOkPR x D = O) :
    fieldM x 0 ≠ lit 3 := by
  obtain ⟨t,F,ρ,rfl|rfl,_⟩ := (treeCodeOk_iff x D).mp h
  · rw [codeTreeM, fieldM_node3_0]; exact lit_ne (by decide)
  · rw [codeTreeResM, fieldM_node3_0]; exact lit_ne (by decide)

theorem check_eq (x D : M) :
    at2 check x D = O ↔
    (∃ w ρ : M, x = wrap w ρ ∧ at2 baseOk w (frame w) = O ∧
      closedRenM ρ = O ∧ paintBrM ρ (frame w) = D) ∨ at2 treeCodeOkPR x D = O := by
  have e : at2 check x D = O ↔
      (if fieldM x 0 = lit 3 then
        (x = wrap (fieldM x 1) (fieldM x 2) ∧
         at2 baseOk (fieldM x 1) (frame (fieldM x 1)) = O ∧
         closedRenM (fieldM x 2) = O ∧ paintBrM (fieldM x 2) (frame (fieldM x 1)) = D)
       else at2 treeCodeOkPR x D = O) := by
    unfold at2 check
    have h0 : push x (push D Fin.elim0) 0 = x := rfl
    have h1 : push x (push D Fin.elim0) 1 = D := rfl
    simp only [pMatchIte, fieldE, Equations.proj, h0, h1, pAndE, pEqE, oneE, twoE, pNode2E]
    split
    · simp only [ite_one_iff]; rfl
    · rfl
  rw [e]
  constructor
  · split
    · exact fun h => Or.inl ⟨_,_,h⟩
    · exact Or.inr
  · rintro (⟨w,ρ,rfl,hw,hr,hD⟩|h)
    · rw [wrap,fieldM_node2_0,ite_eq_left rfl,fieldM_node2_1,fieldM_node2_2]
      exact ⟨rfl,hw,hr,hD⟩
    · rwa [ite_eq_right (tree_tag h)]

theorem wrap_ok {w D ρ : M} (hw : at2 baseOk w D = O) (hr : closedRenM ρ = O) :
    at2 check (wrap w ρ) (paintBrM ρ D) = O := by
  have e := ((base_iff ..).mp hw).1
  apply (check_eq ..).mpr
  rw [← e]
  exact Or.inl ⟨w,ρ,rfl,e.symm ▸ hw,hr,rfl⟩

theorem tree_ok {x D : M} (h : at2 treeCodeOkPR x D = O) : at2 check x D = O :=
  (check_eq ..).mpr (.inr h)

theorem tree_price {x D : M} (h : at2 treeCodeOkPR x D = O) :
    at1 price x = at1 treeCodePlanPR x := by
  unfold at1 price
  rw [pMatchIte, Equations.proj, show push x Fin.elim0 0 = x from rfl, ite_eq_right (tree_tag h)]

theorem wrap_price (w ρ : M) : at1 price (wrap w ρ) = plan w := by
  unfold at1 price wrap
  simp only [pMatchIte, fieldE, Equations.proj, show push (node2M 3 w ρ) Fin.elim0 0 = node2M 3 w ρ from rfl,
    fieldM_node2_0,ite_true,fieldM_node2_1]
  rfl

theorem nonzero {x D : M} (ok : at2 check x D = O) : at1 price x ≠ Z := by
  rcases (check_eq ..).mp ok with ⟨w,ρ,rfl,h,_⟩|h
  · rw [wrap_price]; exact base_nz h
  · rw [tree_price h]; exact tree_plan_nz h

theorem specialize_ok {x s n a F t : M}
    (fresh : at2 freshOkPR (pairN s n) (pairN a F) = O)
    (term : at2 termOkPR s t = O)
    (ok : at2 check x (consN (sNegM (plugM (ePM s n) Z a)) F) = O) :
    let y := at2 specialize x (pairN (pairN s n) t)
    at1 price y = at1 price x ∧ at2 check y (consN (sNegM (plugM t Z a)) F) = O := by
  intro y
  rcases (check_eq ..).mp ok with ⟨w,ρ,rfl,hw,hr,eq⟩|h
  · let σ := consN (bindM s n t) Z
    have hσ : closedRenM σ = O := (closedRenM_cons ..).mpr
      ⟨((termOkM_iff ..).mp term).1, ((termOkM_iff ..).mp term).2, closedRenM_Z⟩
    have ey : y = wrap w (compRenM σ ρ) := by
      unfold y specialize at2 wrap
      have h0 : push (node2M 3 w ρ) (push (pairN (pairN s n) t) Fin.elim0) 0 = node2M 3 w ρ := rfl
      have h1 : push (node2M 3 w ρ) (push (pairN (pairN s n) t) Fin.elim0) 1 = pairN (pairN s n) t := rfl
      simp only [pMatchIte, fieldE, Equations.proj, h0, h1, fieldM_node2_0,
        ite_true, pNode2E, fieldM_node2_1, fieldM_node2_2, twoE, oneE]
      change node2M 3 w (compRenM (at1 StockD4CodeHeader.initialRenPR (pairN (pairN s n) t)) ρ) = _
      rw [StockD4CodeHeader.initialRen_eval]; rfl
    rw [ey, wrap_price, wrap_price]
    have idF := paintBrM_Z_idem hr (frame w)
    rw [eq, paintBrM_cons, paintSignedM_neg] at idF
    have idA : paintEM Z (plugM (ePM s n) Z a) = plugM (ePM s n) Z a := by
      have z := congrArg (fun u => fieldM (Aperture.PRA.head u) 1) idF
      simpa only [headCons,sNegM,fieldM_node1_1] using z
    have idTail : paintBrM Z F = F := by
      simpa only [tailCons] using congrArg Aperture.PRA.tail idF
    have k := wrap_ok hw (closedRenM_compRenM hσ hr)
    obtain ⟨ha,hF⟩ := (freshOkM_iff ..).mp fresh
    unfold σ at k
    rw [paintBrM_compRenM, eq, paintBrM_cons, paintSignedM_neg,
      paintEM_spec_plug ha idA, paintBrM_extend_fresh hF, idTail] at k
    exact ⟨rfl,k⟩
  · have ey : y = at2 treeCodeSpecPR x (pairN (pairN s n) t) := by
      unfold y specialize at2
      rw [pMatchIte,Equations.proj,show push x (push (pairN (pairN s n) t) Fin.elim0) 0 = x from rfl,ite_eq_right (tree_tag h)]
    rw [ey]
    have h' := tree_spec_ok fresh term h
    rw [tree_price h',tree_price h]
    exact ⟨tree_spec_plan h,tree_ok h'⟩

end StockSponsor.PRA.Delayed
#print axioms StockSponsor.PRA.Delayed.tree_intro
#print axioms StockSponsor.PRA.Delayed.specialize_ok
