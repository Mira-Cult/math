import StockModelOriginalCutSelect
import StockModelStaticJoin

/-! Model equation for the first actual tag-8 subcall. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCutFirstCall
open Bridge Code
open StockWordFields (field_model)
open StockSponsor.Static (Task Clause Calc Rep input)
open StockSponsor.Static.Rules
open StockModelStaticJoin (leftPC)
open StockModelCutSource (field_cut)
variable {M : Type} [Ops M] [Model M]

def rawChild (w : M) (arm : Nat) :=
  pairN (StockWordFields.nth (F w) arm) (G w)

def src : PR 1 := .proj 0
def sceneRaw : PR 1 := pair (one first (one Code.second src))
  (pair (one Code.second (one Code.second src)) StockSponsor.Static.Occurrence.inferAt.out.pr)
def argLeftRaw : PR 1 :=
  one (pair (StockIndexedUnifiedPRArithmetic.field (one (one first src) src) 2)
    (pair (one first (one sceneRaw src)) (one first (one Code.second (one sceneRaw src))))) src
def entryRaw : PR 1 :=
  pair (Aperture.Code.constant 0) (pair src
    (pair (Aperture.Code.constant 0) (pair src (inc argLeftRaw))))

set_option maxHeartbeats 2000000 in
theorem exact_bytes : caseCut.box.entry = entryRaw := rfl

private theorem pair1 (x y : PR 1) (w : M) :
    at1 (pair x y) w = pairN (at1 x w) (at1 y w) := by
  unfold at1
  rw [pairE]
private theorem inc1 (x : PR 1) (w : M) : at1 (inc x) w = S (at1 x w) := by
  unfold at1
  rw [incE]
private theorem comp1 (p x : PR 1) (w : M) : at1 (one p x) w = at1 p (at1 x w) := by
  unfold at1
  rw [oneE]
  rfl
private theorem field1 (x : PR 1) (i : Nat) (w : M) :
    at1 (StockIndexedUnifiedPRArithmetic.field x i) w = StockWordFields.nth (at1 x w) i := by
  unfold at1
  rw [field_model]
private theorem proj1 (w : M) : at1 (.proj 0) w = w := by
  unfold at1
  rw [Equations.proj]
  rfl
private theorem const0 (w : M) : at1 (Aperture.Code.constant 0) w = Z := Equations.zero _

set_option linter.unusedSimpArgs false in
theorem entry (A L R ctx roof : M) :
    let w := StockModelOriginalCutSelect.key A L R ctx roof
    at1 caseCut.box.entry w = leftPC w (leftPC w (S (pairN L (pairN ctx roof)))) := by
  let w := StockModelOriginalCutSelect.key A L R ctx roof
  have src_ : StockWordFields.nth (F w) 2 = L := by
    change StockWordFields.nth (F (StockModelOriginalCutSelect.key A L R ctx roof)) 2 = L
    rw [StockModelOriginalCutSelect.key,fstPair]
    simp [StockModelCutSource.cutWord,StockModelSourceGrammar.vec,StockWordFields.nth,
      StockWordFields.tailN,tailCons,headCons]
  have env : G w = pairN ctx roof := by
    change G (StockModelOriginalCutSelect.key A L R ctx roof) = _
    rw [StockModelOriginalCutSelect.key,sndPair]
  have first : F (G w) = ctx := by rw [env,fstPair]
  have rest : G (G w) = roof := by rw [env,sndPair]
  change at1 caseCut.box.entry w = _
  rw [exact_bytes]
  simp only [entryRaw,argLeftRaw,sceneRaw,src,leftPC,comp1,pair1,inc1,field1,proj1,const0,
    fE,gE,fstPair,sndPair,src_,first,rest] <;> rfl

#print axioms entry
end Aperture.PRA.StockModelCutFirstCall
