import StockD4ScopedFamilyCode
import StockD4IdRoof

/-! Stronger selected actual source Id. The only residual proof premise is
the independent full canonical target frame check, not an invented Id row.
The source emitters still return immutable base Code201, no runtime view. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4ScopedTerminal
open Bridge Code StockSponsor.PRA
open StockD4CodeHeader (mk instr instr_mk plan plan_mk and_eval)
open StockD4ScopedFamilyCode (codeOk step local_pass branches clauses)
open StockD4CodeMux (select chosen)
open StockD4FrameSort (frameOk)
open StockD4CodeIntro (header_here arity_three_of)
open StockD4CanonicalCheck (shape_eval)
open StockD4CodeSigned (vals)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockD4OldRootSigned (FmPR)
open StockD4LeafInfer (tagWord firstArg)
open StockD4OriginalTerminal (idSeat)
open StockSponsor.Static.Occurrence (target inferAt)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem link_here (F a j k : M)
    (ready : at1 frameOk F = O) (lj : j <ₚ at1 lenPR F) (lk : k <ₚ at1 lenPR F)
    (hp : valAtM j F = sPosM a) (hn : valAtM k F = sNegM a) :
    at2 codeOk (mk F (linkM j k) (node3M 11 j k a)) F = O := by
  let w := mk F (linkM j k) (node3M 11 j k a)
  let d := StockD4ScopedFamilyCode.step
  have t : (lit 11 : M) ≠ lit 0 ∧ (lit 11 : M) ≠ lit 1 ∧ (lit 11 : M) ≠ lit 2 ∧ (lit 11 : M) ≠ lit 3 ∧
      (lit 11 : M) ≠ lit 4 ∧ (lit 11 : M) ≠ lit 5 ∧ (lit 11 : M) ≠ lit 6 ∧ (lit 11 : M) ≠ lit 7 ∧
      (lit 11 : M) ≠ lit 8 ∧ (lit 11 : M) ≠ lit 9 ∧ (lit 11 : M) ≠ lit 10 := by
    exact ⟨lit_ne (by decide),lit_ne (by decide),lit_ne (by decide),lit_ne (by decide),lit_ne (by decide),lit_ne (by decide),lit_ne (by decide),lit_ne (by decide),lit_ne (by decide),lit_ne (by decide),lit_ne (by decide)⟩
  rcases t with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
  have bd : eval StockD4CodeBasic.linkCheck (vals d w) = O := by
    apply (StockD4CodeBasicGeneral.link_eval d w).mpr
    dsimp only [w]
    rw [instr_mk,fieldM_node3_1,fieldM_node3_2,fieldM_node3_3,StockD4CodeHeader.frame_mk,plan_mk]
    exact ⟨⟨lj,hp⟩,⟨lk,hn⟩,rfl⟩
  refine (local_pass w F).mpr
    ⟨StockD4CodeHeader.frame_mk _ _ _,header_here _ _ _ _ (planReserveM_nz _),ready,?_⟩
  rw [chosen]
  have e : fieldM (instr w) 0 = lit 11 := by dsimp only [w]; rw [instr_mk,fieldM_node3_0]
  rw [e]
  simp [clauses,branches,StockD4CodeMux.branches,select,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]
  rw [and_eval,shape_eval]
  refine ⟨?_,bd⟩
  dsimp only [w]
  rw [instr_mk]
  exact arity_three_of 11 rfl j k a

theorem bot_here (F j : M)
    (ready : at1 frameOk F = O) (lj : j <ₚ at1 lenPR F) (hp : valAtM j F = sPosM eBotM) :
    at2 codeOk (mk F (haltAtM j) (node1M 10 j)) F = O := by
  let w := mk F (haltAtM j) (node1M 10 j)
  let d := StockD4ScopedFamilyCode.step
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
  refine (local_pass w F).mpr
    ⟨StockD4CodeHeader.frame_mk _ _ _,header_here _ _ _ _ (planReserveM_nz _),ready,?_⟩
  rw [StockD4CodeMux.chosen]
  have e : fieldM (instr w) 0 = lit 10 := by dsimp only [w]; rw [instr_mk,fieldM_node1_0]
  rw [e]
  simp [clauses,branches,StockD4CodeMux.branches,select,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  rw [StockD4CodeHeader.and_eval,shape_eval]
  refine ⟨?_,bd⟩
  dsimp only [w]
  rw [instr_mk]
  change node1M 10 j = consN (lit 10) (consN (fieldM (node1M 10 j) 1) Z)
  rw [fieldM_node1_1]
  rfl


theorem id_actual (p c b : M) (tag : tagWord p = lit 0)
    (valid : at1 inferAt.out.pr (pairN p (pairN c b)) ≠ Z)
    (ready : at1 frameOk (at1 target.out.pr (pairN p (pairN c b))) = O) :
    let w := pairN p (pairN c b)
    at2 codeOk (at1 StockD4IdRoof.asm w) (at1 target.out.pr w) = O ∧
      plan (at1 StockD4IdRoof.asm w) = at1 StockSponsor.Static.planPR w := by
  intro w
  let F := at1 target.out.pr w
  let a := at1 FmPR (pairN (firstArg p) b)
  let i := at1 idSeat w
  have ht : at1 StockSponsor.Static.Rules.opcode w = lit 0 := by
    rw [StockModelCompilerZero.opcode]
    exact tag
  have p0 := StockD4OriginalTerminal.id_plan w ht
  have fields := StockD4IdRoof.ports p c b tag valid
  rw [StockD4IdRoof.emitted p c b,StockD4CodeHeader.plan_mk]
  constructor
  · rw [p0]
    exact link_here F a i (S i) ready fields.1 fields.2.1 fields.2.2.1 fields.2.2.2
  · rfl

#print axioms link_here
#print axioms bot_here
#print axioms id_actual
end Aperture.PRA.StockD4ScopedTerminal
