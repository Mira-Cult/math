import StockSponsorPRADelayedBound

/-!
**Search terms** · arbitrary fresh base | shifted PA templates | literal opcode | equality proof trees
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

def shift (n : M) : RichGentzen.E → M
  | .p s i => ePM (lit s) (n ⊕ₚ lit i)
  | .slot n => node1M 1 (lit n)
  | .zero => eZeroM
  | .succ a => eSuccM (shift n a)
  | .add a b => eAddM (shift n a) (shift n b)
  | .mul a b => eMulM (shift n a) (shift n b)
  | .abs s a => eAbsM (lit s) (shift n a)
  | .bot => eBotM
  | .eq a b => eEqM (shift n a) (shift n b)
  | .ap a b => eApM (shift n a) (shift n b)
  | .neg a => eNegM (shift n a)
  | .conj a b => eConjM (shift n a) (shift n b)
  | .all s a => eAllM (lit s) (shift n a)

def line (n : M) : Line → M
  | .hyp x y => lnHypM (shift n x) (shift n y)
  | .refl x => lnReflM (shift n x)
  | .sym e => lnSymM (line n e)
  | .trans e f => lnTransM (line n e) (line n f)
  | .succ e => lnSuccM (line n e)
  | .add e f => lnAddM (line n e) (line n f)
  | .mul e f => lnMulM (line n e) (line n f)
  | .inj x y e => lnInjM (shift n x) (shift n y) (line n e)
  | .addZ x => lnAddZM (shift n x)
  | .addS x y => lnAddSM (shift n x) (shift n y)
  | .mulZ x => lnMulZM (shift n x)
  | .mulS x y => lnMulSM (shift n x) (shift n y)

def tree (n : M) : Tree → M
  | .bot => trBotM
  | .clash x y => trClashM (shift n x) (shift n y)
  | .clashE d => trClashEM (line n d)
  | .impossible x d => trImpossibleM (shift n x) (line n d)
  | .notT a p => trNotTM (shift n a) (tree n p)
  | .notF a p => trNotFM (shift n a) (tree n p)
  | .andT a b p => trAndTM (shift n a) (shift n b) (tree n p)
  | .andF a b p q => trAndFM (shift n a) (shift n b) (tree n p) (tree n q)
  | .allT s a w p => trAllTM (lit s) (shift n a) (shift n w) (tree n p)
  | .fresh s a i p => trFreshM (lit s) (shift n a) (n ⊕ₚ lit i) (tree n p)
  | .betaT s a w p => trBetaTM (lit s) (shift n a) (shift n w) (tree n p)
  | .betaF s a w p => trBetaFM (lit s) (shift n a) (shift n w) (tree n p)

theorem small_e (i : Nat) (g : Fin 4 → M) : eval (small i) g = lit i := by
  induction i with
  | zero => rw [small,Equations.zero,lit_zero]
  | succ i ih => rw [small,incE,ih,lit_succ]

theorem emit_e (a : E) (g : Fin 4 → M) : eval (emit a) g = shift (g 3) a := by
  induction a <;> simp_all only [emit,pack,cells,shift,incE,pairE,small_e,addE,Equations.proj,
    Equations.zero] <;> rfl

theorem line_e (a : Line) (g : Fin 4 → M) : eval (linePR a) g = line (g 3) a := by
  induction a <;> simp_all only [linePR,pack,cells,line,incE,pairE,small_e,emit_e,Equations.zero] <;> rfl

theorem raw_e (a : Tree) (g : Fin 4 → M) : eval (rawPR a) g = tree (g 3) a := by
  induction a <;> simp_all only [rawPR,pack,cells,tree,incE,pairE,small_e,emit_e,line_e,addE,
    Equations.proj,Equations.zero] <;> rfl

theorem opcode_e (a : Z3Source.PAAxiom) (n : M) :
    at1 (opcode a) n = tree n (StockPALeavesSymbolicSix.kit [] a) := by
  unfold at1 opcode template
  rw [Equations.comp,raw_e,ite_eq_left rfl,Equations.proj]
  rfl

#print axioms opcode_e
end Template
end StockSponsor.PRA.Delayed
