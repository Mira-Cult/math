import StockModelCutViewPlan
import StockModelCutScope
import StockModelCutHandoff

/-! Exact rank/price for the original local Cut once the authored
pivot and ordered ThinMap are independently sealed. No arbitrary Plan
functions are passed to this theorem. The same original source root
and the two ordered source paths drive both View prices. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCutScopedDebit
open Bridge Code
open StockWordFields (nth)
open StockRawAppend (app)
open StockNextRows (n3 n3_fields withTwo_fields)
open StockStackScore (withOne withTwo)
open StockModelCutHeader (run_original)
open StockModelCutInstruction (execCut cutClos preserved)
open StockModelCutHandoff (runCut captured issued exec_charge)
open StockLocalPayment (Window)
open StockSponsorOriginalImage (planAtPR)
open StockModelCutViewPlan (view planned funded)
open StockCutViewPlan (viewPlanPR)
open StockSponsor.Number (chargePR)
open StockIndexedSourcePRHeap (scopePR)
open StockModelReverseHeap (child)
open StockModelCutSource (cutWord)
open StockModelSourceGrammar (Parsed)
variable {M : Type} [Ops M] [Model M]

def pathAt (p arm : M) : M := app p (consN arm Z)
def leftF (F p A : M) : M :=
  consN (withTwo 19 (at3 StockModelCutRoles.edgePR F p Z) (withOne 18 A)) F
def rightF (F p A : M) : M :=
  consN (withTwo 19 (at3 StockModelCutRoles.edgePR F p O) (withOne 17 A)) F
def leftView (cfg F p A FL ml : M) : M := view (nth cfg 1) (leftF F p A) FL (pathAt p Z) ml
def rightView (cfg F p A FR mr : M) : M := view (nth cfg 1) (rightF F p A) FR (pathAt p O) mr

def before (cfg L R B : M) : M :=
  StockModelCutPrice.sourcePrice (at2 viewPlanPR cfg L) (at2 viewPlanPR cfg R) B

def after (cfg d B : M) : M :=
  StockModelCutPrice.destinationPrice (at2 viewPlanPR cfg (nth (issued d) 3))
    (at2 viewPlanPR cfg (nth d 2)) B

theorem exact (cfg j ctx a L R C current F g p A FL FR ml mr lb rb B : M)
    (live : j ≠ Z) (parse : Parsed .proof (cutWord a L R))
    (scope : at2 scopePR j cfg = S (pairN ctx (cutWord a L R)))
    (lh : at2 planAtPR cfg (pathAt p Z) = S lb)
    (rh : at2 planAtPR cfg (pathAt p O) = S rb) :
    let l := leftView cfg F p A FL ml
    let r := rightView cfg F p A FR mr
    let c := n3 85 C current (withTwo 57 F g)
    let d := runCut c p A l r
    (at2 scopePR (child j Z) cfg = S (pairN ctx L)) ∧
    (at2 scopePR (child j O) cfg = S (pairN ctx R)) ∧
    nth d 1 = C ∧ nth d 2 = r ∧ nth (issued d) 3 = l ∧
    nth (issued d) 4 = withTwo 57 F g ∧ tail (captured d) = g ∧
    at2 viewPlanPR cfg l = planned ml lb ∧ at2 viewPlanPR cfg r = planned mr rb ∧
    Window (at1 chargePR c) (before cfg l r B) (after cfg d B) := by
  let l := leftView cfg F p A FL ml
  let r := rightView cfg F p A FR mr
  let c := n3 85 C current (withTwo 57 F g)
  let d := runCut c p A l r
  let x := at3 StockModelCutRoles.edgePR F p Z
  let y := at3 StockModelCutRoles.edgePR F p O
  have o : d = execCut C (withTwo 57 F g) A x y l r := by
    unfold d runCut c
    rw [(n3_fields 85 C current (withTwo 57 F g)).2.2.2,
      (n3_fields 85 C current (withTwo 57 F g)).2.1]
    dsimp only
    rw [(withTwo_fields 57 F g).2.1,run_original]
  have h := preserved C F g A x y l r
  have h1 : nth d 1 = C := by rw [o]; exact h.1
  have h2 : nth d 2 = r := by rw [o]; exact h.2.1
  have cap : captured d = consN (cutClos A x l (withTwo 57 F g)) g := by
    rw [captured,o]; exact h.2.2.2.1
  have h3 : nth (issued d) 3 = l := by rw [issued,cap,headCons]; exact h.2.2.2.2.1
  have h4 : nth (issued d) 4 = withTwo 57 F g := by rw [issued,cap,headCons]; exact h.2.2.2.2.2
  have h5 : tail (captured d) = g := by rw [cap,tailCons]
  have pl : at2 viewPlanPR cfg l = planned ml lb := funded _ _ _ _ _ _ lh
  have pr : at2 viewPlanPR cfg r = planned mr rb := funded _ _ _ _ _ _ rh
  have kids := StockModelCutScope.both cfg j ctx a L R live parse scope
  change _ ∧ _ ∧ nth d 1 = C ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ Window (at1 chargePR c) _ _
  refine ⟨kids.1,kids.2,h1,h2,h3,h4,h5,pl,pr,?_⟩
  rw [show at1 chargePR c = O from exec_charge _ _ _,before,after,h2,h3,pl,pr]
  exact StockModelCutPrice.rule _ _ _ (Equations.nz _)

#print axioms exact
end Aperture.PRA.StockModelCutScopedDebit
