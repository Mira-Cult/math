import StockD4SourceDownEigen
import StockD4CompanionInvariant
import StockModelCutExactChildPlan
import StockModelCompilerTotal
import StockModelOriginalCompiler

/-! The two source eigen rules use genuinely different fresh-scope
return addresses; no same-context call or recomputed caller Plan. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsor.PRA.Delayed.Eigen
open Aperture.Bridge (PR)
open Aperture.Code
open Aperture.PRA
open StockSponsor.Static (Rep planPR)
open StockSponsor.Static.Rules (At Return mkAllR mkExL caseAllR caseExL opcode)
open StockSponsor.Static.Occurrence (inferAt)
open StockD4EigenSource (allCtx exCtx allScope exScope allSort exSort)
open StockModelCompilerOne (rawEntry rawTurn)
open StockModelCompilerArm (arg)
open StockModelOriginalCutSelect (cutTable)
open StockModelSourceGrammar (Parsed cannot_zero)
open StockD4CompanionInvariant (wanted previous)
open StockD4InferChildEquation (childTable)
open StockWordFields (nth)
open StockD4CodeHeader (plan)
open StockModelCutFirstCall (src)
open StockIndexedSourcePRRoute (stateChildPR childPtr)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]

def finishEigen (bill : PR 1) := one bill (pair (Aperture.Code.right src) (Aperture.Code.left src))
def tagOf (ex : Bool) := if ex then 22 else 20
def key (ex : Bool) : PR 1 := if ex then arg 4 exCtx exScope else arg 4 allCtx allScope
def bill (ex : Bool) : PR 1 :=
  if ex then
    (((At.scenePR (shape:=mkExL)).param Return).Rules_exL (exSort.param Return)
      (Rep.item (A:=Return) (At.word (shape:=mkExL)))).out.pr
  else
    (((At.scenePR (shape:=mkAllR)).param Return).Rules_allR (allSort.param Return)
      (Rep.item (A:=Return) (At.word (shape:=mkAllR)))).out.pr

set_option maxHeartbeats 2600000 in
theorem bytes (ex : Bool) :
    ∃ d, cutTable[tagOf ex]? = some d ∧ d.entry = rawEntry (key ex) ∧
      d.turn = rawTurn (key ex) (finishEigen (bill ex)) := by
  cases ex
  · exact ⟨caseAllR.box,rfl,rfl,rfl⟩
  · exact ⟨caseExL.box,rfl,rfl,rfl⟩

theorem sort_key (ex : Bool) (p c b : M) :
    let w := pairN p (pairN c b)
    let C := at1 StockIndexedSourcePRContext.pushPR (pairN c (nth p 1))
    ∃ n : M, at1 (key ex) w =
      pairN (nth p 4) (pairN C (consN (pairN (nth p 1) (ePM (nth p 1) n)) b)) := by
  intro w C
  cases ex
  · change ∃ n, at1 (arg 4 allCtx allScope) w = _
    rw [StockModelCompilerArm.arg_value,StockD4EigenSource.all_ctx,StockD4EigenSource.all_scope]
    exact ⟨at1 StockD4EigenSource.allName.out.pr w,rfl⟩
  · change ∃ n, at1 (arg 4 exCtx exScope) w = _
    rw [StockModelCompilerArm.arg_value,StockD4EigenSource.ex_ctx,StockD4EigenSource.ex_scope]
    exact ⟨at1 StockD4EigenSource.exName.out.pr w,rfl⟩

theorem stored (check' : PR 2) (ex : Bool) (p c b l : M) (parse : Parsed .proof p)
    (tag : Aperture.PRA.head p = lit (tagOf ex))
    (live : at1 inferAt.out.pr (pairN p (pairN c b)) ≠ Z)
    (prev : previous check' (pairN p (pairN c b)) Z l) :
    let w := pairN p (pairN c b)
    let x := at1 (key ex) w
    wanted check' x l ∧ at3 childTable p c Z = at1 inferAt.out.pr x ∧
      at1 planPR w = at1 (bill ex) (pairN (pairN (at1 inferAt.out.pr x) (StockD4CodeHeader.plan l)) w) := by
  intro w x
  let j := tagOf ex
  have eig : j = 20 ∨ j = 22 := by cases ex <;> decide
  have nz : p ≠ Z := fun e => cannot_zero (e ▸ parse)
  obtain ⟨d,sel,st,turn⟩ := bytes ex
  have op : at1 opcode w = lit j := (StockModelCompilerZero.opcode p c b).trans tag
  have ask := (StockModelCompilerAtlas.arityOne w j d op sel (key ex) (finishEigen (bill ex)) st turn).1
  have fund : wanted check' x l := by
    have h := prev.2
    rw [ask,predS] at h
    exact h (Equations.nz _)
  obtain ⟨n,eqx⟩ := sort_key ex p c b
  have hk : StockD4SourceHeight.chosen j false = some 4 := by rcases eig with h|h <;> rw [h] <;> decide
  have demands := StockD4InferStrict.demanded p c b Z j (by omega) tag parse (.inl rfl)
    (by rw [ite_eq_left rfl,hk]; decide) live
  have pt := StockD4SourceHeight.pointer p j tag nz false
  have pt' : at2 childPtr p Z = nth p 4 := by rw [show (Z : M) = if false then O else Z from rfl,pt,hk]
  have valNZ : at2 stateChildPR (pairN c p) Z ≠ Z := by
    intro no
    apply demands
    rw [StockD4InferChildEquation.child_eval,no,condZ]
  have liveK : nth p 4 ≠ Z := by
    intro no
    apply valNZ
    rw [StockD4SourceHeight.state_model,pt',no,condZ]
  have state : at2 stateChildPR (pairN c p) Z =
      S (pairN (at1 StockIndexedSourcePRContext.pushPR (pairN c (nth p 1))) (nth p 4)) := by
    rw [StockD4SourceHeight.state_model,pt',condNZ liveK,StockD4SourceDownEigen.nextCtx_exact p c j tag nz eig]
  have childInf : at3 childTable p c Z = at1 inferAt.out.pr x := by
    rw [show x = pairN (nth p 4)
        (pairN (at1 StockIndexedSourcePRContext.pushPR (pairN c (nth p 1)))
          (consN (pairN (nth p 1) (ePM (nth p 1) n)) b)) from eqx,StockD4InferChildEquation.child_eval,state,condS,predS,sndPair,fstPair,
      StockModelCutRootSequent.infer_model]
    rfl
  refine ⟨fund,childInf,?_⟩
  have smaller : S (F x) ≤ₚ F w := by
    have fit : 0 < (4 : Nat) := by decide
    cases ex
    · exact StockModelCompilerArm.earlier 4 fit allCtx allScope p c b parse
    · exact StockModelCompilerArm.earlier 4 fit exCtx exScope p c b parse
  have parsed : Parsed .proof (F x) := by
    rw [show x = pairN (nth p 4)
        (pairN (at1 StockIndexedSourcePRContext.pushPR (pairN c (nth p 1)))
          (consN (pairN (nth p 1) (ePM (nth p 1) n)) b)) from eqx,fstPair]
    have h := (StockD4SourceHeight.height_and_grammar p c Z parse (.inl rfl) valNZ).1
    rwa [state,predS,sndPair] at h
  have low : F (StockModelCompilerChild.fetched x) = Z := StockModelCompilerTotal.exact x parsed
  have proof := StockModelCompilerOne.result_from w j op d sel (key ex) (finishEigen (bill ex)) st turn smaller low
  rw [StockModelOriginalCompiler.exact]
  change G (StockModelCompilerChild.fetched w) = _
  rw [proof,sndPair,StockModelCutExactChildPlan.response,← fund.2]
  generalize pairN (at1 inferAt.out.pr x) (StockD4CodeHeader.plan l) = v
  unfold finishEigen Aperture.Code.left Aperture.Code.right StockModelCutFirstCall.src at1
  have ve : push (pairN w v) Fin.elim0 0 = pairN w v := rfl
  rw [oneE,pairE,oneE,oneE,Equations.proj,ve,fE,gE,fstPair,sndPair]
  rfl

#print axioms bytes
#print axioms sort_key
#print axioms stored
end StockSponsor.PRA.Delayed.Eigen
