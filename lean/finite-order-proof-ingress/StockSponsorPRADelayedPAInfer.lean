import StockSponsorPRADelayedPAKits

/-!
**Search terms** · PA inference | closed source syntax | theory leaf signed principal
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


open StockIndexedSourcePRInferTheory (numConst tmConst fmConst litNode paPR strict theoryPR seqPR)
open StockIndexedSourcePRNumTransform (buildNode)
open StockIndexedSourcePRLift (fullLiftPR)
open StockIndexedSourcePRSubst (fullSubPR)
open StockIndexedSourcePRScope (srcTag testTag srcField)
open StockD4InferStrict (tag4 compare)
open StockLegacyInitGate (equalEval)
open StockWordFields (const_model)
open StockModelCutInference (seqM)
open Z3Source (NumTm Tm Fm)
open StockD4SourceRoofFactor (neg_cons)
open StockD4OldRootSigned (FmPR)

def numWord : NumTm → M
  | .var i => node1M 0 (lit i)
  | .zero => node0M 1
  | .succ x => node1M 2 (numWord x)
  | .add x y => node2M 3 (numWord x) (numWord y)
  | .mul x y => node2M 4 (numWord x) (numWord y)

def tmWord : Tm → M
  | .num x => node1M 0 (numWord x)
  | .setVar s i => node2M 1 (lit s.level) (lit i)

def fmWord : Fm → M
  | .bot => node0M 0
  | .eq s a b => node3M 1 (lit s.level) (tmWord a) (tmWord b)
  | .mem s a b => node3M 2 (lit s.level) (tmWord a) (tmWord b)
  | .neg a => node1M 3 (fmWord a)
  | .imp a b => node2M 4 (fmWord a) (fmWord b)
  | .and a b => node2M 5 (fmWord a) (fmWord b)
  | .or a b => node2M 6 (fmWord a) (fmWord b)
  | .all s a => node2M 7 (lit s.level) (fmWord a)
  | .ex s a => node2M 8 (lit s.level) (fmWord a)

variable {k : Nat}
theorem num_eval (a : NumTm) (g : Fin k → M) : eval (numConst a) g = numWord a := by
  induction a <;> simp_all only [numConst,litNode,buildNode,List.foldr,incE,pairE,const_model,
    pushE,Equations.zero,numWord] <;> rfl

theorem tm_eval (a : Tm) (g : Fin k → M) : eval (tmConst a) g = tmWord a := by
  cases a <;> simp only [tmConst,litNode,buildNode,List.foldr,incE,pairE,const_model,
    pushE,Equations.zero,tmWord,num_eval] <;> rfl

theorem fm_eval (a : Fm) (g : Fin k → M) : eval (fmConst a) g = fmWord a := by
  induction a <;> simp_all only [fmConst,litNode,buildNode,List.foldr,incE,pairE,const_model,
    pushE,Equations.zero,fmWord,tm_eval] <;> rfl

theorem pa_eval_const (p : PR k) (g : Fin k → M) (a : PAAxiom) (e : eval p g = lit (ax a)) :
    eval (paPR p) g = fmWord a.formula := by
  cases a <;> simp (config := {decide := true}) only [paPR,equalEval,e,ax,Equations.zero,← lit_zero,
    const_model,StockStackGo.lit_eq,ite_true,ite_false,fm_eval]

theorem theory_actual (j : Nat) (p c b : M) (s : Source j p c b) (hi : 23 ≤ j) :
    at1 inferAt.out.pr (pairN p (pairN c b)) = at2 (theoryPR fullLiftPR fullSubPR) p c := by
  have nz : p ≠ Z := fun e => cannot_zero (e ▸ s.1)
  rw [StockD4InferChildEquation.source p c b s.1]
  unfold StockIndexedSourcePRInferAllHeads.localAll
  rw [compare _ j 19 _ _ _ (tag4 p c _ _ j s.2.1 nz),ite_eq_right (by omega : ¬ j < 19),
    compare _ j 23 _ _ _ (tag4 p c _ _ j s.2.1 nz),ite_eq_right (by omega : ¬ j < 23),
    twoE,Equations.proj,Equations.proj]
  rfl

theorem pa_actual (p c b : M) (s : Source 28 p c b) (a : PAAxiom) (e : fieldM p 1 = lit (ax a)) :
    at1 inferAt.out.pr (pairN p (pairN c b)) = seqM Z (consN (fmWord a.formula) Z) := by
  have nz : p ≠ Z := fun q => cannot_zero (q ▸ s.1)
  have live := s.2.2.1
  rw [theory_actual 28 p c b s (by decide)] at live ⊢
  let v := push p (push c Fin.elim0)
  have tg : eval (srcTag (.proj 0)) v = lit 28 := by
    erw [StockD4LeafInfer.tag_eval,Equations.proj]
    exact (StockD4SourceHeight.tag_head p nz).trans s.2.1
  have val : eval (srcField (.proj 0) 0) v = lit (ax a) := by
    erw [StockD4LeafInfer.arg_eval,Equations.proj]
    change firstArg p = _
    conv at e => lhs; rw [← cons_eta p nz,fieldM_cons_succ]
    unfold firstArg
    conv => lhs; rw [← cons_eta p nz,consN,predS,sndPair]
    exact e
  change eval _ v ≠ Z at live
  change eval _ v = _
  unfold theoryPR at live ⊢
  simp (config := {decide := true}) only [testTag,equalEval,tg,const_model,StockStackGo.lit_eq,
    ite_true,ite_false,strict,Equations.zero] at live ⊢
  split at live <;> try contradiction
  rename_i ok
  rw [ite_eq_left ok,StockIndexedSourcePRInferTheory.right,seqPR,pushE,pushE,pushE,
    Equations.zero,pa_eval_const _ _ a val]
  rfl

theorem pa_of_render (hit : ∀ b n : M, ∀ a : PAAxiom,
    render (fmWord a.formula) b = shift n (principal a)) :
    TreeSound (M:=M) 28 make5.out.pr := by
  apply pa_of_mem
  intro p c b s a e D
  have top := pa_actual p c b s a e
  have N := (surface p c b Z Z _ _ top).2.2.2.2
  rw [neg_cons] at N
  obtain ⟨fit,eq⟩ := N.here
  rw [← hit b _ a]
  have m := Anchored.original_membership fit
  rw [eq] at m
  exact m

#print axioms pa_actual
#print axioms pa_of_render
end Template
end StockSponsor.PRA.Delayed
