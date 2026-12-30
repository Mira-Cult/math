import StockD4ScopedFamilyCode
import StockD4CodeIntro

/-! Canonical-language structural introduction. Same Code201 node and
same historical Plan, stronger target frame check and guarded aperture. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4ScopedStructural
open Bridge Code StockSponsor.PRA
open StockD4CodeHeader (mk plan instr frame_mk plan_mk instr_mk and_eval)
open StockD4CodeSigned (vals)
open StockD4ScopedFamilyCode (codeOk step local_pass clauses branches)
open StockD4FrameSort (frameOk)
open StockD4CanonicalCheck (shape shape_eval)
open StockD4CodeMux (select chosen)
open StockD4CodeIntro (cutCode header_here arity_three_of lt_node3_2 two_route)
open StockD4OriginalCutPort (wrapThin)
open StockIndexedUnifiedPRRawRoles (lenPR)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem three (op : PR 2) (n : Nat) (F p a b c : M)
    (ar : StockD4CanonicalCheck.arity n = 3)
    (top : at1 frameOk F = O) (hn : p ≠ Z)
    (hit : select (lit n : M) clauses = some (pAnd (shape n) op))
    (run : eval op (vals StockD4ScopedFamilyCode.step (mk F p (node3M n a b c))) = O) :
    at2 codeOk (mk F p (node3M n a b c)) F = O := by
  let w := mk F p (node3M n a b c)
  refine (local_pass w F).mpr ⟨frame_mk _ _ _,header_here _ _ _ _ hn,top,?_⟩
  rw [chosen,instr_mk,fieldM_node3_0,hit,and_eval,shape_eval,instr_mk]
  exact ⟨arity_three_of n ar a b c,run⟩

theorem frame_of (w F : M) (h : at2 codeOk w F = O) : at1 frameOk F = O :=
  ((local_pass w F).mp h).2.2.1

theorem cut (F a l r : M) (top : at1 frameOk F = O)
    (hl : at2 codeOk l (consN (sNegM a) F) = O)
    (hr : at2 codeOk r (consN (sPosM a) F) = O) :
    at2 codeOk (cutCode F a l r) F = O := by
  let d := StockD4ScopedFamilyCode.step
  let P := cutM (plan l) (plan r)
  let i := node3M 1 a l r
  let w := cutCode F a l r
  change at2 codeOk w F = O
  apply three StockD4CodeBasic.cutCheck 1 F P a l r rfl top
  · exact planReserveM_nz _
  · have h : (lit 1 : M) ≠ lit 0 := lit_ne (by decide)
    simp [clauses,branches,StockD4CodeMux.branches,select,h]
  · apply (StockD4CodeBasicGeneral.cut_eval d w).mpr
    dsimp only [w,cutCode]
    rw [instr_mk,fieldM_node3_1,fieldM_node3_2,fieldM_node3_3,frame_mk,plan_mk]
    have lowl : l <ₚ i := lt_node3_2 1 a l r
    have lowr : r <ₚ i := lt_node3_3 1 a l r
    have low : i <ₚ w := lt_node3_3 201 F P i
    exact ⟨⟨leTrans lowl (leTrans (leStep i) low),hl⟩,
      ⟨leTrans lowr (leTrans (leStep i) low),hr⟩,rfl⟩

theorem thin (F D is c : M) (top : at1 frameOk F = O)
    (route : ∀ j : M, j <ₚ at1 lenPR is → valAtM j is <ₚ at1 lenPR F)
    (selects : selectRowsM is F = D) (hc : at2 codeOk c D = O) :
    at2 codeOk (mk F (thinM is (plan c)) (node3M 0 is D c)) F = O := by
  let d := StockD4ScopedFamilyCode.step
  let P := thinM is (plan c)
  let i := node3M 0 is D c
  let w := mk F P i
  change at2 codeOk w F = O
  apply three StockD4CodeThin.thin 0 F P is D c rfl top
  · exact planReserveM_nz _
  · simp [clauses,branches,StockD4CodeMux.branches,select]
  · apply (StockD4CodeThin.thin_eval d w).mpr
    dsimp only [w,P,i]
    rw [instr_mk,fieldM_node3_1,fieldM_node3_2,fieldM_node3_3,frame_mk,plan_mk]
    have lowc : c <ₚ i := lt_node3_3 0 is D c
    have low : i <ₚ w := lt_node3_3 201 F P i
    exact ⟨route,selects,⟨leTrans lowc (leTrans (leStep i) low),hc⟩,rfl⟩

theorem original_thin (a b c : M)
    (h : at2 codeOk c (consN a (consN b Z)) = O) :
    at2 codeOk (wrapThin (consN a (consN b Z)) c) (consN a (consN b Z)) = O :=
  thin _ _ _ _ (frame_of _ _ h) (two_route a b).1 (two_route a b).2 h

#print axioms frame_of
#print axioms cut
#print axioms thin
end Aperture.PRA.StockD4ScopedStructural
