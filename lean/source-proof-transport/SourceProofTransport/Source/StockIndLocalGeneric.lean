import SourceProofTransport.Source.StockIndPreparedReady
import SourceProofTransport.Source.StockIndOriginalStationary

/-! Expose the original open-constructor Local membership independently
of the R(n) smoke. This does not assume either covariance output. -/
set_option maxHeartbeats 65000
set_option pp.maxSteps 340
namespace StockIndLocalGeneric
open Z3Source RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope (Request)
open StockIndMatrixEnvelope StockIndOuterShell StockIndInvShell
open StockIndPreparedReady

def AJob (r : Request) (φ : Fm) (P S Z : E) : SiteHole :=
  ⟨pathTop ++ ([0,0,0,0,0,0]++tailPath),qL r φ P (park r P S Z)⟩
def BJob (r : Request) (φ : Fm) (P S Z : E) : SiteHole :=
  ⟨pathTop ++ ([0,0,0,0,0,1]++tailPath),qR r φ P (park r P S Z)⟩

theorem localOfBlueprint (r : Request) (φ : Fm) (P S Z : E) (T : Tree)
    (p : Prepared r) (skeleton : p.plan = StockIndPrepareTotal.blueprint r φ P S Z T)
    (hk : 1 < r.context.length)
    (typedW : OK r.context.length [] (W P) (.obj 1))
    (src : neg (.arr Z (.arr (Step P S) (Goal P))) ∈ r.target)
    (yesOK : (yes r P S Z).check r.context.length
      (StockPALeavesSymbolicSix.rightT (Guard P) (callA r P S Z) (StockIndOuterShell.V r P S Z)) = true)
    (stepAudit : T.check r.context.length (neg (.induct (W P))::StockIndPrepareTotal.invRoof r P S Z) = true) :
    let C := park r P S Z
    let Wrp := fun u => top r P S Z T (common P C u)
    let a := leftPrincipal P C
    let b := rightPrincipal P C
    let l := StockIndInvShell.L r φ P C
    let rr := StockIndInvShell.R r φ P C
    Local p (AJob r φ P S Z) (BJob r φ P S Z) (F P C) a b Wrp l rr
      (fun u => Wrp (.andF a b (l u) (rr .bot))) := by
  let C := park r P S Z
  let k := r.context.length
  have seq : p.plan.holes = [AJob r φ P S Z,BJob r φ P S Z] := by
    rw [skeleton,topRoster,rows]
    rfl
  have w := StockGroundTarget.closedOfOK typedW
  have root := topShell (r := r) (P := P) (S := S) (Z := Z) (T := T) typedW src yesOK stepAudit
  have inv := commonShell (P := P) (C := C) (k := k) w (List.Mem.head _)
  have branches := branchChecks (k := k) hk r φ P C
  have paths := branchPair (r := r) (φ := φ) (P := P) (C := C) w
  have outer : StockIndCheckedShell.Shell k r.target (F P C) (fun x => top r P S Z T (common P C x)) :=
    StockIndOuterShell.chain (f := top r P S Z T) (g := common P C) root inv
  refine ⟨seq,outer,List.Mem.head _,branches.1,branches.2,?_,?_⟩
  · rw [skeleton,topDraft]
    exact topRoute w paths.1
  · intro x
    exact topRoute w (paths.2 x)

end StockIndLocalGeneric
