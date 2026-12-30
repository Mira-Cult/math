import StockSponsorPRADelayedTemplateCheck

/-!
**Search terms** · PA templates | ground check | symbolic arithmetic leaves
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


open RichGentzen (Br Signed bound)
open RichGentzen.Signed (pos neg)


open StockPALeavesSymbolicSix (kit)
def principal (a : PAAxiom) := RichGentzen.form (fun _ _ => .zero) a.formula

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
theorem ok_succNeZero : accept (kit [] .succNeZero) [.neg (principal .succNeZero)] = true := by
  decide +kernel
#print axioms ok_succNeZero

theorem ok_succInj : accept (kit [] .succInj) [.neg (principal .succInj)] = true := by
  decide +kernel
#print axioms ok_succInj

theorem ok_addZero : accept (kit [] .addZero) [.neg (principal .addZero)] = true := by
  decide +kernel
#print axioms ok_addZero

theorem ok_addSucc : accept (kit [] .addSucc) [.neg (principal .addSucc)] = true := by
  decide +kernel
#print axioms ok_addSucc

theorem ok_mulZero : accept (kit [] .mulZero) [.neg (principal .mulZero)] = true := by
  decide +kernel
#print axioms ok_mulZero

theorem ok_mulSucc : accept (kit [] .mulSucc) [.neg (principal .mulSucc)] = true := by
  decide +kernel
#print axioms ok_mulSucc

theorem checked (a : PAAxiom) : accept (kit [] a) [.neg (principal a)] = true := by
  cases a
  · exact ok_succNeZero
  · exact ok_succInj
  · exact ok_addZero
  · exact ok_addSucc
  · exact ok_mulZero
  · exact ok_mulSucc

theorem installed (D : M) (a : PAAxiom)
    (mem : memM (sNegM (shift (brRoofM D) (principal a))) D = O) :
    treeCheckM (tree (brRoofM D) (kit [] a)) D = O := by
  apply reflect _ _ (checked a)
  constructor
  · intro x hx
    rw [List.mem_singleton] at hx
    subst x
    exact mem
  · intro i _
    exact leParts _ _

theorem pa_of_mem
    (principal_hit : ∀ p c b : M, Source 28 p c b → ∀ a : PAAxiom, fieldM p 1 = lit (ax a) →
      let D := at1 target.out.pr (pairN p (pairN c b))
      memM (sNegM (shift (brRoofM D) (principal a))) D = O) :
    TreeSound (M:=M) 28 make5.out.pr := by
  intro p c b h
  obtain ⟨a,e⟩ := pa_code h
  rw [make5_eval p c b a e]
  exact installed _ _ (principal_hit p c b h a e)

#print axioms installed
#print axioms pa_of_mem
end Template
end StockSponsor.PRA.Delayed
