import StockSponsorPRADelayedTemplateLine

/-!
**Search terms** · finite tree checker | shifted-template reflection | arbitrary PRA model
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


def accept : Tree → Br → Bool
  | .bot,C => decide (Signed.pos .bot ∈ C)
  | .clash x y,C => decide (Signed.pos (.ap x y) ∈ C) && decide (Signed.neg (.ap x y) ∈ C)
  | .clashE d,C => acceptedLine C d && decide (Signed.neg (.eq d.ends.1 d.ends.2) ∈ C)
  | .impossible x d,C => acceptedLine C d && decide (d.ends = (.succ x,.zero))
  | .notT a p,C => decide (Signed.pos (.neg a) ∈ C) && accept p (.neg a::C)
  | .notF a p,C => decide (Signed.neg (.neg a) ∈ C) && accept p (.pos a::C)
  | .andT a b p,C => decide (Signed.pos (.conj a b) ∈ C) && accept p (.pos a::.pos b::C)
  | .andF a b p q,C => decide (Signed.neg (.conj a b) ∈ C) &&
      accept p (.neg a::C) && accept q (.neg b::C)
  | .allT s a t p,C => decide (Signed.pos (.all s a) ∈ C) && closed t 0 &&
      accept p (.pos (E.plug t 0 a)::C)
  | .fresh s a i p,C => decide (Signed.neg (.all s a) ∈ C) && decide (a.roof ≤ i) &&
      decide (bound C ≤ i) && accept p (.neg (E.plug (.p s i) 0 a)::C)
  | .betaT s a t p,C => decide (Signed.pos (.ap (.abs s a) t) ∈ C) &&
      accept p (.pos (E.plug t 0 a)::C)
  | .betaF s a t p,C => decide (Signed.neg (.ap (.abs s a) t) ∈ C) &&
      accept p (.neg (E.plug t 0 a)::C)

theorem reflect {n D : M} {C : Br} (h : Carries n C D) (t : Tree) (ok : accept t C = true) :
    treeCheckM (tree n t) D = O := by
  induction t generalizing C D <;> rw [tree] <;>
    simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at ok
  case bot => exact treeCheck_bot (h.mem _ ok)
  case clash x y => exact treeCheck_clash (h.mem _ ok.1) (h.mem _ ok.2)
  case clashE d =>
    refine treeCheck_clashE (line_valid h _ ok.1) ?_
    rw [ends,fstPair,sndPair]
    exact h.mem _ ok.2
  case impossible x d =>
    refine treeCheck_impossible (line_valid h _ ok.1) ?_
    rw [ends,ok.2]; rfl
  case notT a p ih => exact treeCheck_notT (h.mem _ ok.1) (ih (h.push (.neg a)) ok.2)
  case notF a p ih => exact treeCheck_notF (h.mem _ ok.1) (ih (h.push (.pos a)) ok.2)
  case andT a b p ih =>
    exact treeCheck_andT (h.mem _ ok.1) (ih ((h.push (.pos b)).push (.pos a)) ok.2)
  case andF a b p q ih ig =>
    exact treeCheck_andF (h.mem _ ok.1.1) (ih (h.push (.neg a)) ok.1.2) (ig (h.push (.neg b)) ok.2)
  case allT s a w p ih =>
    refine treeCheck_allT (h.mem _ ok.1.1) ⟨wf _ _,close _ _ 0 ok.1.2⟩ ?_
    erw [plug n a w 0]
    exact ih (h.push (.pos _)) ok.2
  case fresh s a i p ih =>
    refine treeCheck_fresh (h.mem _ ok.1.1.1) (upper _ _ _ ok.1.1.2) (h.roof _ ok.1.2) ?_
    erw [plug n a (.p s i) 0]
    exact ih (h.push (.neg _)) ok.2
  case betaT s a w p ih =>
    refine treeCheck_betaT (h.mem _ ok.1) ?_
    erw [plug n a w 0]
    exact ih (h.push (.pos _)) ok.2
  case betaF s a w p ih =>
    refine treeCheck_betaF (h.mem _ ok.1) ?_
    erw [plug n a w 0]
    exact ih (h.push (.neg _)) ok.2

#print axioms reflect
end Template
end StockSponsor.PRA.Delayed
