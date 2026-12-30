import StockD4EigenSource
import StockD4InferStrict
import StockD4SourceDownSame

/-! Actual model-local validity at both original eigen continuations.
The captured numerical nominal is extracted from the selected old entry,
not introduced by this proof. Fresh-site binding beyond sort legality is
a later, independent property of the canonical family checker. -/
set_option warningAsError true
set_option autoImplicit false
namespace Aperture.PRA.StockD4SourceDownEigen
open Bridge Code StockSponsor.PRA
open StockSponsor.Static (Branch)
open StockSponsor.Static.Rules (caseAllR caseExL)
open StockModelSourceGrammar (Parsed cannot_zero)
open StockModelCompilerArm (arg)
open StockModelCompilerOne (rawEntry)
open StockModelCompilerAtlas (askAt)
open StockD4SourceLegal (valid scopeOk)
open StockD4EigenSource (allCtx exCtx allScope exScope allName exName)
open StockWordFields (nth)
open StockIndexedSourcePRRoute (stateChildPR childPtr nextCtx)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem entryEval (k : PR 1) (w : M) :
    at1 (rawEntry k) w = pairN Z (pairN w (pairN Z (pairN w (S (at1 k w))))) := by
  let v := push w Fin.elim0
  have v0 : v 0 = w := rfl
  change eval (rawEntry k) v = _
  unfold rawEntry
  simp only [pairE,incE,constE,StockSponsor.PRA.lit_zero,Equations.proj,v0,
    StockModelCutFirstCall.src]
  rfl

theorem driven (w : M) (j : Nat) (tag : at1 StockSponsor.Static.Rules.opcode w = lit j)
    (eig : j = 20 ∨ j = 22) (b : Branch) (k : PR 1)
    (pick : StockModelOriginalCutSelect.cutTable[j]? = some b)
    (bytes : b.entry = rawEntry k) :
    at2 askAt w Z = S (at1 k w) ∧ at2 askAt w O = Z := by
  obtain ⟨br,c,s,z,picked,entry,ret⟩ := StockModelCompilerArm.unary_eigen j eig
  have h : br = b := Option.some.inj (picked.symm.trans pick)
  subst br
  have also := StockModelCompilerAtlas.arityOne w j b tag pick (arg 4 c s) z entry ret
  have same := congrArg (fun t => at1 t w) (entry.symm.trans bytes)
  rw [entryEval,entryEval] at same
  have sKey := congrArg (fun t : M => G (G (G (G t)))) same
  simp only [sndPair] at sKey
  exact ⟨also.1.trans sKey,also.2⟩

theorem nextCtx_exact (p c : M) (j : Nat) (tag : head p = lit j)
    (nz : p ≠ Z) (eig : j = 20 ∨ j = 22) :
    at2 nextCtx p c = at1 StockIndexedSourcePRContext.pushPR (pairN c (nth p 1)) := by
  let v := push p (push c Fin.elim0)
  have v0 : v 0 = p := rfl
  have v1 : v 1 = c := rfl
  have tg : eval (StockIndexedSourcePRBounds.srcTag (.proj 0)) v = lit j := by
    rw [StockD4LeafInfer.tag_eval,Equations.proj,v0,StockD4SourceHeight.tag_head p nz,tag]
  have sel : j ∈ [20,22] := by rcases eig with rfl|rfl <;> decide
  change eval nextCtx v = _
  unfold nextCtx
  rw [StockModelCutRoutes.group _ _ _ _ _ tg,ite_eq_left sel,oneE,pairE,Equations.proj,v1,
    StockD4SourceHeight.field_raw _ _ _ (by rw [Equations.proj,v0]; exact nz),Equations.proj,v0]

theorem scope_leaf (s n b : M) (old : at1 scopeOk b = O) :
    at1 scopeOk (consN (pairN s (ePM s n)) b) = O :=
  (StockD4SourceLegal.scope_ok_cons _ _ _).mpr ⟨StockD4TermSortNominal.visible s n,old⟩

theorem args (p c b : M) (j : Nat) (tag : head p = lit j) (eig : j = 20 ∨ j = 22) :
    let w := pairN p (pairN c b)
    ∃ n : M, at2 askAt w Z =
      S (pairN (nth p 4) (pairN (at1 StockIndexedSourcePRContext.pushPR (pairN c (nth p 1)))
        (consN (pairN (nth p 1) (ePM (nth p 1) n)) b))) ∧ at2 askAt w O = Z := by
  intro w
  have t : at1 StockSponsor.Static.Rules.opcode w = lit j :=
    (StockModelCompilerZero.opcode p c b).trans tag
  rcases eig with e|e
  · subst j
    have go := driven w 20 t (.inl rfl) caseAllR.box (arg 4 allCtx allScope)
      rfl StockD4EigenSource.all_entry
    rw [StockModelCompilerArm.arg_value,StockD4EigenSource.all_ctx,StockD4EigenSource.all_scope] at go
    exact ⟨at1 allName.out.pr w,go⟩
  · subst j
    have go := driven w 22 t (.inr rfl) caseExL.box (arg 4 exCtx exScope)
      rfl StockD4EigenSource.ex_entry
    rw [StockModelCompilerArm.arg_value,StockD4EigenSource.ex_ctx,StockD4EigenSource.ex_scope] at go
    exact ⟨at1 exName.out.pr w,go⟩

theorem child (p c b a x : M) (j : Nat) (tag : head p = lit j) (eig : j = 20 ∨ j = 22)
    (parse : Parsed .proof p) (parent : at1 valid (pairN p (pairN c b)) = O)
    (bit : a = Z ∨ a = O)
    (ask : at2 askAt (pairN p (pairN c b)) a = S x) :
    at1 valid x = O := by
  let w := pairN p (pairN c b)
  let k := nth p 4
  let s := nth p 1
  let c' := at1 StockIndexedSourcePRContext.pushPR (pairN c s)
  have nz : p ≠ Z := fun e => cannot_zero (e ▸ parse)
  obtain ⟨n,hL,hR⟩ := args p c b j tag eig
  have left : a = Z := by
    rcases bit with az|ao
    · exact az
    · rw [ao,hR] at ask
      exact False.elim (StockModelCompilerMenu.no_hit _ ask)
  rw [left,hL] at ask
  have xeq : x = pairN k (pairN c' (consN (pairN s (ePM s n)) b)) :=
    (Equations.inj _ _ ask).symm
  have validParent := (StockD4SourceLegal.actual _ _ _).mp parent
  have hk : StockD4SourceHeight.chosen j false = some 4 := by rcases eig with rfl|rfl <;> decide
  have lo : j < 29 := by omega
  have demands := StockD4InferStrict.demanded p c b Z j lo tag parse (.inl rfl)
    (by rw [ite_eq_left rfl,hk]; decide) validParent.2.1
  have pt := StockD4SourceHeight.pointer p j tag nz false
  have pt' : at2 childPtr p Z = k := by rw [show (Z : M) = if false then O else Z from rfl,pt,hk]
  have vNZ : at2 stateChildPR (pairN c p) Z ≠ Z := by
    intro no
    apply demands
    rw [StockD4InferChildEquation.child_eval,no,condZ]
  have liveK : k ≠ Z := by
    intro no
    apply vNZ
    rw [StockD4SourceHeight.state_model,pt',no,condZ]
  have state : at2 stateChildPR (pairN c p) Z = S (pairN c' k) := by
    rw [StockD4SourceHeight.state_model,pt',condNZ liveK,nextCtx_exact p c j tag nz eig]
  have gr := (StockD4SourceHeight.height_and_grammar p c Z parse (.inl rfl) vNZ).1
  rw [state,predS,sndPair] at gr
  rw [StockD4InferChildEquation.child_eval,state,condS,predS,sndPair,fstPair] at demands
  rw [xeq]
  apply (StockD4SourceLegal.actual _ _ _).mpr
  refine ⟨gr,?_,scope_leaf s n b validParent.2.2⟩
  rw [StockModelCutRootSequent.infer_model]
  exact demands

theorem local_down (w x a : M) (parse : Parsed .proof (F w))
    (parent : at1 valid w = O) (bit : a = Z ∨ a = O)
    (ask : at2 askAt w a = S x) : at1 valid x = O := by
  by_cases allR : head (F w) = lit 20
  · have e : pairN (F w) (pairN (F (G w)) (G (G w))) = w := by rw [StockPairRaw.pair_eta,StockPairRaw.pair_eta]
    exact child (F w) (F (G w)) (G (G w)) a x 20 allR (.inl rfl) parse (e.symm ▸ parent) bit (e.symm ▸ ask)
  · by_cases exL : head (F w) = lit 22
    · have e : pairN (F w) (pairN (F (G w)) (G (G w))) = w := by rw [StockPairRaw.pair_eta,StockPairRaw.pair_eta]
      exact child (F w) (F (G w)) (G (G w)) a x 22 exL (.inr rfl) parse (e.symm ▸ parent) bit (e.symm ▸ ask)
    · exact StockD4SourceDownSame.local_down w x a parse ⟨allR,exL⟩ parent bit ask

#print axioms args
#print axioms child
#print axioms local_down
end Aperture.PRA.StockD4SourceDownEigen
