import StockD4CodeIntro
import StockModelCompilerZero
import StockModelOriginalCompiler
import StockSponsorTerminalCodes

/-! Existing historical all-model original terminal Plan equations, using
the genuine branch entry with its exact source guard index. Subsequent
Code201 receives the same ordered operands, not the first pretty match. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4OriginalTerminal
open Bridge Code StockSponsor.PRA
open StockSponsor.Static (Rep)
open StockSponsor.Static.Rules (At caseId caseBotL mkBotL)
open StockD4CodeHeader (mk instr instr_mk plan plan_mk)
open StockD4CanonicalCheck (codeOk)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockD4CodeSigned (vals)
open StockD4CodeMux (branches select)
open StockD4CanonicalCheck (clauses shape shape_eval spelling local_pass)
open StockD4CodeIntro (header_here three_intro)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def idSeat : PR 1 := ((At.scenePR (shape:=Z3Source.Pf.id)).first.Paths_left0).out.pr
def botSeat : PR 1 := ((At.scenePR (shape:=mkBotL)).first.Paths_left0).out.pr

theorem id_entry : caseId.box.entry =
    pNode1 7 (pNode2 9 (pNode1 0 idSeat) (pNode1 0 (add idSeat (constant 1)))) := rfl

theorem bot_entry : caseBotL.box.entry =
    pNode1 7 (pNode2 9 (pNode1 0 botSeat) (pNode2 4 (pNode0 6) (pNode0 1))) := rfl

theorem id_plan (w : M) (tag : at1 StockSponsor.Static.Rules.opcode w = lit 0) :
    at1 StockSponsor.Static.planPR w = linkM (at1 idSeat w) (S (at1 idSeat w)) := by
  obtain ⟨b,hit,e⟩ := StockModelCompilerZero.exact w 0 (.inl rfl) tag
  have z : b = caseId.box := (Option.some.inj hit).symm
  rw [StockModelOriginalCompiler.exact]
  change G (StockModelCompilerChild.fetched w) = _
  rw [e,sndPair,z,id_entry]
  unfold at1
  simp only [pNode1E,pNode2E,addE,constE]
  rw [show (lit 1 : M) = S Z from rfl,addS,addZ]
  rfl

theorem bot_plan (w : M) (tag : at1 StockSponsor.Static.Rules.opcode w = lit 1) :
    at1 StockSponsor.Static.planPR w = haltAtM (at1 botSeat w) := by
  obtain ⟨b,hit,e⟩ := StockModelCompilerZero.exact w 1 (.inr (.inl rfl)) tag
  have z : b = caseBotL.box := (Option.some.inj hit).symm
  rw [StockModelOriginalCompiler.exact]
  change G (StockModelCompilerChild.fetched w) = _
  rw [e,sndPair,z,bot_entry]
  unfold at1
  simp only [pNode1E,pNode2E,pNode0E]
  rfl

theorem link_here (term : PR 2) (F a j k : M)
    (lj : j <ₚ at1 lenPR F) (lk : k <ₚ at1 lenPR F)
    (hp : valAtM j F = sPosM a) (hn : valAtM k F = sNegM a) :
    at2 (codeOk term) (mk F (linkM j k) (node3M 11 j k a)) F = O := by
  let w := mk F (linkM j k) (node3M 11 j k a)
  let d := StockD4CanonicalCheck.step term
  have t : (lit 11 : M) ≠ lit 0 ∧ (lit 11 : M) ≠ lit 1 ∧ (lit 11 : M) ≠ lit 2 ∧ (lit 11 : M) ≠ lit 3 ∧
      (lit 11 : M) ≠ lit 4 ∧ (lit 11 : M) ≠ lit 5 ∧ (lit 11 : M) ≠ lit 6 ∧ (lit 11 : M) ≠ lit 7 ∧
      (lit 11 : M) ≠ lit 8 ∧ (lit 11 : M) ≠ lit 9 ∧ (lit 11 : M) ≠ lit 10 := by
    exact ⟨lit_ne (by decide),lit_ne (by decide),lit_ne (by decide),lit_ne (by decide),lit_ne (by decide),lit_ne (by decide),lit_ne (by decide),lit_ne (by decide),lit_ne (by decide),lit_ne (by decide),lit_ne (by decide)⟩
  rcases t with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
  apply three_intro term StockD4CodeBasic.linkCheck 11 F (linkM j k) j k a rfl
  · exact planReserveM_nz _
  · simp only [clauses,branches,List.map_cons,select,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,
      ite_eq_right h3,ite_eq_right h4,ite_eq_right h5,ite_eq_right h6,ite_eq_right h7,ite_eq_right h8,ite_eq_right h9,ite_eq_right h10,ite_true]
  · apply (StockD4CodeBasicGeneral.link_eval d w).mpr
    dsimp only [w]
    rw [instr_mk,fieldM_node3_1,fieldM_node3_2,fieldM_node3_3,StockD4CodeHeader.frame_mk,plan_mk]
    exact ⟨⟨lj,hp⟩,⟨lk,hn⟩,rfl⟩

theorem bot_here (term : PR 2) (F j : M)
    (lj : j <ₚ at1 lenPR F) (hp : valAtM j F = sPosM eBotM) :
    at2 (codeOk term) (mk F (haltAtM j) (node1M 10 j)) F = O := by
  let w := mk F (haltAtM j) (node1M 10 j)
  let d := StockD4CanonicalCheck.step term
  have bd : eval StockD4CodeBasic.botCheck (vals d w) = O := by
    apply (StockD4CodeBasicGeneral.bot_eval d w).mpr
    dsimp only [w]
    rw [instr_mk,fieldM_node1_1,StockD4CodeHeader.frame_mk,plan_mk]
    exact ⟨⟨lj,hp⟩,rfl⟩
  have t : (lit 10 : M) ≠ lit 0 ∧ (lit 10 : M) ≠ lit 1 ∧ (lit 10 : M) ≠ lit 2 ∧ (lit 10 : M) ≠ lit 3 ∧
      (lit 10 : M) ≠ lit 4 ∧ (lit 10 : M) ≠ lit 5 ∧ (lit 10 : M) ≠ lit 6 ∧ (lit 10 : M) ≠ lit 7 ∧
      (lit 10 : M) ≠ lit 8 ∧ (lit 10 : M) ≠ lit 9 := by
    exact ⟨lit_ne (by decide),lit_ne (by decide),lit_ne (by decide),lit_ne (by decide),lit_ne (by decide),lit_ne (by decide),lit_ne (by decide),lit_ne (by decide),lit_ne (by decide),lit_ne (by decide)⟩
  rcases t with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  refine (local_pass term w F).mpr
    ⟨StockD4CodeHeader.frame_mk _ _ _,header_here _ _ _ _ (planReserveM_nz _),?_⟩
  rw [StockD4CodeMux.chosen]
  have e : fieldM (instr w) 0 = lit 10 := by dsimp only [w]; rw [instr_mk,fieldM_node1_0]
  rw [e]
  simp only [clauses,branches,List.map_cons,select,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,
    ite_eq_right h4,ite_eq_right h5,ite_eq_right h6,ite_eq_right h7,ite_eq_right h8,ite_eq_right h9,ite_true]
  rw [StockD4CodeHeader.and_eval,shape_eval]
  refine ⟨?_,bd⟩
  dsimp only [w]
  rw [instr_mk]
  change node1M 10 j = consN (lit 10) (consN (fieldM (node1M 10 j) 1) Z)
  rw [fieldM_node1_1]
  rfl

#print axioms id_plan
#print axioms bot_plan
#print axioms link_here
#print axioms bot_here
end Aperture.PRA.StockD4OriginalTerminal
