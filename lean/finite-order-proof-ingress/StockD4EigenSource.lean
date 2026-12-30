import StockD4SourceAsked

/-! The two actual authored eigen compiler entry words. ExL's quote includes
its original extra negative binder matrix; no common constant day or
synthetic support name is inserted. -/
set_option warningAsError true
set_option autoImplicit false
namespace Aperture.PRA.StockD4EigenSource
open Bridge Code StockSponsor.PRA
open StockSponsor.Static
open StockSponsor.Static.Rules
open StockSponsor.Static.Occurrence
open StockModelCompilerArm (arg oldCtx oldScope)
open StockModelCompilerOne (rawEntry)
open StockIndexedUnifiedPRPaint (pushPR)
open StockModelEmptyGuardRoster (one_m two_m)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (proof)
open StockIndexedUnifiedPRArithmetic (inspectNode)
variable {M : Type} [Ops M] [Model M]

def allScene := At.scenePR (shape:=mkAllR)
def allSort := At.operand (shape:=mkAllR) 1 (fun z => z.1)
  (by intro z; unfold mkAllR; rw [proof,source_node,inspectNode]; rfl)
def allRho := allScene.second.first
def allRoof := allRho.Scope_roof allScene.first allScene.second.second
def allName := allRoof.RichGentzen_bound

def exScene := At.scenePR (shape:=mkExL)
def exSort := At.operand (shape:=mkExL) 1 (fun z => z.1)
  (by intro z; unfold mkExL; rw [proof,source_node,inspectNode]; rfl)
def exForm := At.operand (shape:=mkExL) 2 (fun z => z.2.1)
  (by intro z; unfold mkExL; rw [proof,source_node,inspectNode]; rfl)
def exRho := exScene.second.first
def exMatrix := (exRho.Scope_bind exSort).Scope_expression exForm
def exGuard := exSort.E_guard (Rep.K 0).E_slot
def exExtra := (exSort.level.E_all (exGuard.E_conj exMatrix).E_neg).Signed_neg
def exRoof := exExtra.cons (exRho.Scope_roof exScene.first exScene.second.second)
def exName := exRoof.RichGentzen_bound

def allCtx : PR 1 := (allScene.first.Ctx_push allSort).out.pr
def exCtx : PR 1 := (exScene.first.Ctx_push exSort).out.pr
def allScope : PR 1 := (allRho.Scope_hold allSort (allSort.level.E_p allName)).out.pr
def exScope : PR 1 := (exRho.Scope_hold exSort (exSort.level.E_p exName)).out.pr

set_option maxHeartbeats 3000000 in
theorem all_entry : caseAllR.box.entry = rawEntry (arg 4 allCtx allScope) := rfl
set_option maxHeartbeats 3000000 in
theorem ex_entry : caseExL.box.entry = rawEntry (arg 4 exCtx exScope) := rfl

def sortPR : PR 1 := StockIndexedUnifiedPRArithmetic.field (one first (.proj 0)) 1
def newCtx : PR 1 := one StockIndexedSourcePRContext.pushPR (pair oldCtx sortPR)
def newScope (n : PR 1) : PR 1 := pushPR (pair sortPR (pNode2 0 sortPR n)) oldScope

theorem sort_words :
    allSort.out.pr = StockIndexedUnifiedPRArithmetic.field (one (one first (.proj 0)) (.proj 0)) 1 ∧
    exSort.out.pr = allSort.out.pr := ⟨rfl,rfl⟩

theorem scene_words :
    allScene.first.out.pr = oldCtx ∧ exScene.first.out.pr = oldCtx ∧
    allRho.out.pr = oldScope ∧ exRho.out.pr = oldScope := ⟨rfl,rfl,rfl,rfl⟩

theorem decoded_sort (p c b : M) : at1 allSort.out.pr (pairN p (pairN c b)) =
    StockWordFields.nth p 1 := by
  rw [sort_words.1]
  unfold at1
  rw [StockWordFields.field_model,oneE,Equations.proj]
  change StockWordFields.nth (at1 (one first (.proj 0)) (pairN p (pairN c b))) 1 = _
  rw [StockModelEmptyGuardRoster.one_m,StockModelEmptyGuardRoster.src_m,StockModelEmptyGuardRoster.first_m,fstPair]

theorem old_ctx (p c b : M) :
    at1 oldCtx (pairN p (pairN c b)) = c := by
  have q := StockModelCompilerArm.same_value (M:=M) 1 p c b
  rw [StockModelCompilerArm.same,StockModelCompilerArm.arg_value] at q
  exact congrArg (fun z => F (G z)) q |> fun h => by
    simpa only [fstPair,sndPair] using h

theorem old_scope (p c b : M) :
    at1 oldScope (pairN p (pairN c b)) = b := by
  have q := StockModelCompilerArm.same_value (M:=M) 1 p c b
  rw [StockModelCompilerArm.same,StockModelCompilerArm.arg_value] at q
  exact congrArg (fun z => G (G z)) q |> fun h => by
    simpa only [sndPair] using h

theorem all_ctx (p c b : M) : at1 allCtx (pairN p (pairN c b)) =
    at1 StockIndexedSourcePRContext.pushPR (pairN c (StockWordFields.nth p 1)) := by
  change at1 (one StockIndexedSourcePRContext.pushPR (pair allScene.first.out.pr allSort.out.pr)) _ = _
  rw [one_m]
  have eq : at1 (pair allScene.first.out.pr allSort.out.pr) (pairN p (pairN c b)) =
      pairN (at1 allScene.first.out.pr (pairN p (pairN c b))) (at1 allSort.out.pr (pairN p (pairN c b))) := by
    unfold at1
    rw [pairE]
  rw [eq,scene_words.1,old_ctx,decoded_sort]

theorem ex_ctx (p c b : M) : at1 exCtx (pairN p (pairN c b)) =
    at1 StockIndexedSourcePRContext.pushPR (pairN c (StockWordFields.nth p 1)) := by
  change at1 (one StockIndexedSourcePRContext.pushPR (pair exScene.first.out.pr exSort.out.pr)) _ = _
  rw [one_m]
  have eq : at1 (pair exScene.first.out.pr exSort.out.pr) (pairN p (pairN c b)) =
      pairN (at1 exScene.first.out.pr (pairN p (pairN c b))) (at1 exSort.out.pr (pairN p (pairN c b))) := by
    unfold at1
    rw [pairE]
  rw [eq,scene_words.2.1,old_ctx,sort_words.2,decoded_sort]

theorem all_scope (p c b : M) :
    let w := pairN p (pairN c b)
    let s := StockWordFields.nth p 1
    at1 allScope w = consN (pairN s (ePM s (at1 allName.out.pr w))) b := by
  intro w s
  change at1 (inc (pair (pair allSort.out.pr
    (inc (pair (constant 0) (inc (pair allSort.out.pr (inc
      (pair allName.out.pr (constant 0)))))))) allRho.out.pr)) w = _
  let v := push w Fin.elim0
  change eval _ v = _
  simp only [incE,pairE,constE,StockSponsor.PRA.lit_zero]
  change consN (pairN (at1 allSort.out.pr w) (node2M 0 (at1 allSort.out.pr w) (at1 allName.out.pr w)))
    (at1 allRho.out.pr w) = _
  rw [scene_words.2.2.1]
  unfold w
  rw [decoded_sort,old_scope]
  rfl

theorem ex_scope (p c b : M) :
    let w := pairN p (pairN c b)
    let s := StockWordFields.nth p 1
    at1 exScope w = consN (pairN s (ePM s (at1 exName.out.pr w))) b := by
  intro w s
  change at1 (inc (pair (pair exSort.out.pr
    (inc (pair (constant 0) (inc (pair exSort.out.pr (inc
      (pair exName.out.pr (constant 0)))))))) exRho.out.pr)) w = _
  let v := push w Fin.elim0
  change eval _ v = _
  simp only [incE,pairE,constE,StockSponsor.PRA.lit_zero]
  change consN (pairN (at1 exSort.out.pr w) (node2M 0 (at1 exSort.out.pr w) (at1 exName.out.pr w)))
    (at1 exRho.out.pr w) = _
  rw [scene_words.2.2.2,sort_words.2]
  unfold w
  rw [decoded_sort,old_scope]
  rfl

#print axioms all_entry
#print axioms ex_entry
#print axioms all_scope
#print axioms ex_scope
end Aperture.PRA.StockD4EigenSource
