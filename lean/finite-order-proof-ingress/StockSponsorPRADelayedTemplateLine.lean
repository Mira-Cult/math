import StockSponsorPRADelayedTemplateExpr

/-!
**Search terms** · signed formula inclusion | PA line reflection | fresh-base context extension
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

def sign (n : M) : Signed → M
  | .pos a => sPosM (shift n a)
  | .neg a => sNegM (shift n a)

structure Carries (n : M) (C : Br) (D : M) : Prop where
  mem : ∀ x ∈ C, memM (sign n x) D = O
  roof : ∀ i : Nat, bound C ≤ i → brRoofM D ≤ₚ n ⊕ₚ lit i

variable {n D : M} {C : Br}

theorem Carries.push (h : Carries n C D) (x : Signed) :
    Carries n (x::C) (consN (sign n x) D) := by
  constructor
  · intro y hy
    rw [memM_cons]
    rcases List.mem_cons.mp hy with rfl|m
    · exact ite_eq_left rfl
    · split
      · rfl
      · exact h.mem _ m
  · intro i hi
    rw [brRoofM_cons,maxM_le_iff]
    cases x <;> rw [bound,Nat.max_le] at hi <;>
      simp only [sign,sPosM,sNegM,fieldM_node1_1] <;>
      exact ⟨upper _ _ _ hi.1,h.roof i hi.2⟩

def acceptedLine (C : Br) : Line → Bool
  | .hyp x y => decide (Signed.pos (.eq x y) ∈ C)
  | .sym d | .succ d => acceptedLine C d
  | .inj x y d => acceptedLine C d && decide (d.ends = (x.succ,y.succ))
  | .add d e | .mul d e => acceptedLine C d && acceptedLine C e
  | .trans d e => acceptedLine C d && acceptedLine C e && decide (d.ends.2 = e.ends.1)
  | _ => true

attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false
theorem ends (n : M) (d : Line) :
    lineEndsM (line n d) = pairN (shift n d.ends.1) (shift n d.ends.2) := by
  induction d <;> rw [line,lineEndsM_rec,Line.ends] <;>
    simp_all (config := {decide := true}) only [lnHypM,lnReflM,lnSymM,lnTransM,lnSuccM,
      lnAddM,lnMulM,lnInjM,lnAddZM,lnAddSM,lnMulZM,lnMulSM,fieldM_node1_0,fieldM_node1_1,
      fieldM_node2_0,fieldM_node2_1,fieldM_node2_2,fieldM_node3_0,fieldM_node3_1,
      fieldM_node3_2,StockStackGo.lit_eq,ite_true,ite_false,fstPair,sndPair,shift]

theorem line_valid (h : Carries n C D) (d : Line) (ok : acceptedLine C d = true) :
    lineCheckM (line n d) D = O := by
  induction d <;> rw [line,lineCheckM_rec] <;>
    simp (config := {decide := true}) only [lnHypM,lnReflM,lnSymM,lnTransM,lnSuccM,
      lnAddM,lnMulM,lnInjM,lnAddZM,lnAddSM,lnMulZM,lnMulSM,fieldM_node1_0,fieldM_node1_1,
      fieldM_node2_0,fieldM_node2_1,fieldM_node2_2,fieldM_node3_0,fieldM_node3_1,
      fieldM_node3_2,fieldM_node3_3,StockStackGo.lit_eq,ite_true,ite_false,ite_one_iff]
  all_goals simp only [acceptedLine,Bool.and_eq_true,decide_eq_true_eq] at ok
  case hyp x y => exact h.mem (.pos (.eq x y)) ok
  case inj x y d ih =>
    refine ⟨ih ok.1,?_⟩
    rw [ends,ok.2]; rfl
  case trans d e ih ig =>
    refine ⟨ih ok.1.1,ig ok.1.2,?_⟩
    rw [ends,ends,fstPair,sndPair,ok.2]
  all_goals first
    | apply_assumption; exact ok
    | exact ⟨by apply_assumption; exact ok.1,by apply_assumption; exact ok.2⟩

#print axioms line_valid
#print axioms ends
end Template
end StockSponsor.PRA.Delayed
