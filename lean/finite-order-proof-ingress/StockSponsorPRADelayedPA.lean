import StockSponsorPRADelayedTemplate

/-!
**Search terms** · PA code range | make5 selection | arbitrary model provider opcode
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


open StockD4CodeHeader (instr_mk frame_mk plan_mk)
open StockD4CompanionInvariant (wanted previous)
open StockD4LeafInfer (tagWord firstArg)
open StockSponsor.Static.Occurrence (target inferAt)

namespace Template
open RichGentzen (E Line Tree)
open StockIndexedSuccNeNumerical (W small pack cells)
open StockPackedPAShift (emit)
open StockIndexedSponsorPAStaticDialect (linePR rawPR opcode template)


open Static (Rep)
open Static.Provider (make5)
open Z3Source (PAAxiom)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (ax)
open StockModelSourceGrammar (Parsed pickModel proof_node cannot_zero)
open StockSponsorSourceWordCheck (clauses)
open StockWordFields (nth)
open StockIndexedSponsorPAStaticDialect.Rep (paMaterial)

theorem field_nth (p : M) (i : Nat) : fieldM p i = nth p i := by
  have h := fieldE (.proj 0) i (push p Fin.elim0)
  rw [StockWordFields.field_model,Equations.proj] at h
  exact h.symm

theorem pa_code {p c b : M} (h : Source 28 p c b) :
    ∃ a : PAAxiom, fieldM p 1 = lit (ax a) := by
  have nz : p ≠ Z := fun e => cannot_zero (e ▸ h.1)
  have m := (proof_node _ _).mp (show Parsed .proof (consN (Aperture.PRA.head p) (tail p))
    from (cons_eta p nz).symm ▸ h.1)
  rw [h.2.1] at m
  simp (config := {decide := true}) only [clauses,pickModel,StockStackGo.lit_eq,
    ite_false,ite_true] at m
  have low : nth (tail p) 0 <ₚ lit 6 := m.2.1
  obtain ⟨i,hi,e⟩ := below_lit _ _ low
  have pe : fieldM p 1 = lit i := by rw [field_nth]; exact e
  have cases' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨.succNeZero,pe⟩
  · exact ⟨.succInj,pe⟩
  · exact ⟨.addZero,pe⟩
  · exact ⟨.addSucc,pe⟩
  · exact ⟨.mulZero,pe⟩
  · exact ⟨.mulSucc,pe⟩

theorem pa_eval {X : Type} {u : X → Nat} {a : X → PAAxiom} {B : X → RichGentzen.Br}
    (p : Rep u a) (q : Rep u B) (w : M) (z : PAAxiom) (h : at1 p.out.pr w = lit (ax z)) :
    at1 (p.pa q).out.pr w = tree (brRoofM (at1 q.out.pr w)) (StockPALeavesSymbolicSix.kit [] z) := by
  have select : at1 (p.pa q).out.pr w = at1 (paMaterial z q).out.pr w := by
    unfold Rep.pa
    apply caseTag_hit h
    cases z <;> rfl
  rw [select,paMaterial,Calc_map_M,rep_bound,opcode_e]

theorem make5_eval (p c b : M) (z : PAAxiom) (h : fieldM p 1 = lit (ax z)) :
    at1 make5.out.pr (requestAt p c b) =
      tree (brRoofM (at1 target.out.pr (pairN p (pairN c b)))) (StockPALeavesSymbolicSix.kit [] z) := by
  unfold make5
  rw [pa_eval _ _ _ z]
  · unfold Rep.Request_target
    rw [Rep_second_M,Rep_second_M,Rep.requestFields]
    change tree (brRoofM (G (G (at1 (Rep.ofInput _).first.out.pr _)))) _ = _
    rw [Rep_first_M,Rep_ofInput_M,requestAt,fstPair,reqM,sndPair,sndPair]
  · rw [Rep_extract_M,Rep_second_M,Rep_ofInput_M,requestAt,sndPair]; exact h

#print axioms pa_code
#print axioms make5_eval
end Template
end StockSponsor.PRA.Delayed
