import StockD4CanonicalCheck
import StockD4CodeBasicGeneral
import StockD4OriginalCutPort

/-! Constructor introduction in the actual shared anchored Code201 checker.
It is not a free certificate wrapper: ordered child frames, already
accepted code and exact target spends are used in the same prior table. -/
set_option autoImplicit false
set_option warningAsError true

namespace Aperture.PRA.StockD4CodeIntro
open Bridge Code StockSponsor.PRA
open StockD4CodeHeader (mk frame plan instr frame_mk plan_mk instr_mk and_eval eq_eval nz_eval packed)
open StockD4CodeSigned (vals fields childGood)
open StockD4CanonicalCheck (codeOk local_pass shape shape_eval spelling clauses)
open StockD4CodeBasic (header)
open StockD4CodeMux (chosen select branches)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockModelStaticList2 (twoSlots)
open StockD4OriginalCutPort (wrapThin)
open StockPairRaw (mass mass_strict)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def cutCode (F a l r : M) := mk F (cutM (plan l) (plan r)) (node3M 1 a l r)

theorem header_here (d : PR 2) (F p i : M) (hn : p ≠ Z) :
    eval header (vals d (mk F p i)) = O := by
  let w := mk F p i
  change eval header (vals d w) = O
  rw [header,and_eval,eq_eval,nz_eval,packed,(fields d w).1,(fields d w).2.1,(fields d w).2.2.1,
    (fields d w).2.2.2]
  dsimp only [w]
  rw [frame_mk,plan_mk,instr_mk]
  exact ⟨rfl,hn⟩

theorem arity_three_of (n : Nat) (h : StockD4CanonicalCheck.arity n = 3) (a b c : M) :
    node3M n a b c = spelling n (node3M n a b c) := by
  rw [spelling,h]
  change node3M n a b c = consN (lit n)
    (consN (fieldM (node3M n a b c) 1)
      (consN (fieldM (node3M n a b c) 2) (consN (fieldM (node3M n a b c) 3) Z)))
  rw [fieldM_node3_1,fieldM_node3_2,fieldM_node3_3]
  rfl

theorem three_intro (term op : PR 2) (n : Nat) (F p a b c : M)
    (ar : StockD4CanonicalCheck.arity n = 3)
    (hn : p ≠ Z) (hit : select (lit n : M) (clauses term) = some (pAnd (shape n) op))
    (run : eval op (vals (StockD4CanonicalCheck.step term) (mk F p (node3M n a b c))) = O) :
    at2 (codeOk term) (mk F p (node3M n a b c)) F = O := by
  let w := mk F p (node3M n a b c)
  refine (local_pass term w F).mpr ⟨frame_mk _ _ _,header_here _ _ _ _ hn,?_⟩
  rw [chosen,instr_mk,fieldM_node3_0,hit,and_eval,shape_eval,instr_mk]
  exact ⟨arity_three_of n ar a b c,run⟩

theorem lt_node3_2 (n : Nat) (a b c : M) : b <ₚ node3M n a b c := by
  have h := mass_strict 4 (node3M n a b c) (node3M_ne_zero n a b c)
  simp only [mass,node3M,headCons,tailCons,addZ] at h
  exact leTrans (leSucc (leTrans (leTrans (leParts b c) (leParts' a (b ⊕ₚ c)))
    (leParts' (lit n) (a ⊕ₚ (b ⊕ₚ c))))) h

theorem cut (term : PR 2) (F a l r : M)
    (hl : at2 (codeOk term) l (consN (sNegM a) F) = O)
    (hr : at2 (codeOk term) r (consN (sPosM a) F) = O) :
    at2 (codeOk term) (cutCode F a l r) F = O := by
  let d := StockD4CanonicalCheck.step term
  let P := cutM (plan l) (plan r)
  let i := node3M 1 a l r
  let w := cutCode F a l r
  change at2 (codeOk term) w F = O
  apply three_intro term StockD4CodeBasic.cutCheck 1 F P a l r rfl
  · exact planReserveM_nz _
  · unfold clauses branches List.map select
    rw [ite_eq_right (lit_ne (by decide : 1 ≠ 0)),List.map_cons,select,ite_eq_left rfl]
  · apply (StockD4CodeBasicGeneral.cut_eval d w).mpr
    dsimp only [w,cutCode]
    rw [instr_mk,fieldM_node3_1,fieldM_node3_2,fieldM_node3_3,frame_mk,plan_mk]
    have lowl : l <ₚ i := lt_node3_2 1 a l r
    have lowr : r <ₚ i := lt_node3_3 1 a l r
    have low : i <ₚ w := lt_node3_3 201 F P i
    have hwl : l <ₚ w := leTrans lowl (leTrans (leStep i) low)
    have hwr : r <ₚ w := leTrans lowr (leTrans (leStep i) low)
    exact ⟨⟨hwl,hl⟩,⟨hwr,hr⟩,rfl⟩

theorem thin (term : PR 2) (F D is c : M)
    (route : ∀ j : M, j <ₚ at1 lenPR is → valAtM j is <ₚ at1 lenPR F)
    (selects : selectRowsM is F = D) (hc : at2 (codeOk term) c D = O) :
    at2 (codeOk term) (mk F (thinM is (plan c)) (node3M 0 is D c)) F = O := by
  let d := StockD4CanonicalCheck.step term
  let P := thinM is (plan c)
  let i := node3M 0 is D c
  let w := mk F P i
  change at2 (codeOk term) w F = O
  apply three_intro term StockD4CodeThin.thin 0 F P is D c rfl
  · exact planReserveM_nz _
  · unfold clauses branches List.map select
    rw [ite_eq_left rfl]
  · apply (StockD4CodeThin.thin_eval d w).mpr
    dsimp only [w,P,i]
    rw [instr_mk,fieldM_node3_1,fieldM_node3_2,fieldM_node3_3,frame_mk,plan_mk]
    have lowc : c <ₚ i := lt_node3_3 0 is D c
    have low : i <ₚ w := lt_node3_3 201 F P i
    exact ⟨route,selects,⟨leTrans lowc (leTrans (leStep i) low),hc⟩,rfl⟩

theorem below_two (j : M) (lt : j <ₚ S (S Z)) : j = Z ∨ j = O := by
  by_cases j0 : j = Z
  · exact .inl j0
  · right
    have hp : P j ≤ₚ (Z : M) := by
      have h : S j ≤ₚ S (S Z) := lt
      rw [← pos j0] at h
      exact lePred (lePred h)
    have p0 : P j = Z := by
      by_cases q : P j = Z
      · exact q
      · have h := hp
        rw [← pos q] at h
        exact False.elim (noSuccZ _ h)
    rw [← pos j0,p0]
    rfl

theorem at_first (a b : M) : valAtM Z (consN a (consN b Z)) = a := by
  rw [valAtM,runZ,headCons]

theorem at_second (a b : M) : valAtM O (consN a (consN b Z)) = b := by
  change valAtM (S Z) (consN a (consN b Z)) = _
  rw [valAtM,runS,runZ,tailPR_cons,headCons]

theorem two_route (a b : M) :
    let F := consN a (consN b Z)
    (∀ j : M, j <ₚ at1 lenPR (twoSlots : M) → valAtM j twoSlots <ₚ at1 lenPR F) ∧
      selectRowsM twoSlots F = F := by
  intro F
  have n : at1 lenPR (twoSlots : M) = S (S Z) := by rw [twoSlots,lenPR_cons,lenPR_cons,lenPR_Z]
  have m : at1 lenPR F = S (S Z) := by dsimp only [F]; rw [lenPR_cons,lenPR_cons,lenPR_Z]
  constructor
  · intro j lt
    rw [n] at lt
    rw [m]
    rcases below_two j lt with h|h
    · rw [h,twoSlots,at_first]
      exact leStep (S Z)
    · rw [h,twoSlots,at_second]
      exact leR (S (S Z))
  · unfold twoSlots
    rw [selectRowsM_cons,selectRowsM_cons,selectRowsM_Z]
    dsimp only [F]
    rw [at_first,at_second]

theorem original_thin (term : PR 2) (a b c : M)
    (h : at2 (codeOk term) c (consN a (consN b Z)) = O) :
    at2 (codeOk term) (wrapThin (consN a (consN b Z)) c) (consN a (consN b Z)) = O :=
  thin term _ _ _ _ (two_route a b).1 (two_route a b).2 h

#print axioms cut
#print axioms thin
#print axioms original_thin
end Aperture.PRA.StockD4CodeIntro
