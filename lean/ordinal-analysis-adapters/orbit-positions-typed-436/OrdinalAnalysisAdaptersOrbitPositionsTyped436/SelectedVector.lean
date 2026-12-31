import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedNodeHighRaw
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.VectorCoordinateRepresentation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
universe u
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics
variable {g : Nat}

/-- Actual lexical copy bank after the represented source value has
been substituted into the exported vector function. -/
def rawVectorBankTemplate : Term := (Tm.lam (cnGraded g [])
  (copyCoordinate (Tm.var 1 rfl (LG g [])) (Tm.var 0 rfl (cnGraded g []))) : Tm g [] [L] (.arr CN W)).term
def rawVectorBank (x : Term) : Term := (rawVectorBankTemplate (g:=g)).plug x

def rawVector (x : Term) : Term := (vectorAt (Tm.var 0 rfl (LG g [])) : Tm g [] [L] PL).term.plug x

theorem rawVectorEq (x : Term) : rawVector (g:=g) x=rawRecord [.arr CN W,L] [rawVectorBank (g:=g) x,x] := by
  unfold rawVector vectorAt
  rw [plPairTerm]
  unfold Term.plug rawVectorBank rawVectorBankTemplate
  rw [rawRecordSub]
  rfl

theorem rawVectorValue (x : Term) : Value (rawVector (g:=g) x) := .gen _ _
theorem rawVectorBankValue (x : Term) : Value (rawVectorBank (g:=g) x) := .lam _ _

theorem rawVectorTop (x : Term) (hx : Value x) : Silent (Abstract.rawTop (rawVector (g:=g) x)) x := by
  rw [rawVectorEq]
  exact rawProjectEval [.arr CN W,L] L 0 _ _ rfl (by simp)
    (.cons (.refl _) (rawVectorBankValue x) (.cons (.refl _) hx .nil))
theorem rawVectorBankProject (x : Term) (hx : Value x) : Silent (Abstract.rawBank (rawVector (g:=g) x)) (rawVectorBank (g:=g) x) := by
  rw [rawVectorEq]
  exact rawProjectEval [.arr CN W,L] (.arr CN W) 1 _ _ rfl (by simp)
    (.cons (.refl _) (rawVectorBankValue x) (.cons (.refl _) hx .nil))

theorem vectorFnSilent (x : Term) (hx : Value x) : Silent (.app (vectorFn (g:=g) (Δ:=[]) (Γ:=[])).term x) (rawVector (g:=g) x) :=
  silentBeta L _ hx

namespace Abstract
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) (sys : RawOccurrences I lt g) [DecidableEq I] [DecidableRel lt]

/-- Root extraction of the actual exported vector function is correct on
all represented source trees, even when the argument initially computes. -/
theorem selectedVectorRoot {b : I} (o : sys.Occ) (h : sys.tag o=b) (x : Term) (t : ClassTree wf b) (r : STree wf sys b t x) :
    SLocal wf sys b o t (.app (vectorFn (g:=g) (Δ:=[]) (Γ:=[])).term x) := by
  obtain ⟨v,e,hv,k⟩ := (streeEq wf sys b t x).mp r
  rw [slocalEq wf sys]
  refine ⟨rawVector (g:=g) v,silentTrans (silentAppR e (.lam _ _)) (vectorFnSilent v hv),rawVectorValue v,?_⟩
  simp only [h,ite_true]
  exact streePrefix wf sys b t (rawVectorTop v hv) ((streeEq wf sys b t v).mpr ⟨v,.refl _,hv,k⟩)

/-- The larger-root vector case reduces to the designated smaller child
and the actual copy bank. The only premise is the smaller-child copy
property at the normalized source value, explicitly separated from
vector correctness at the current root. -/
theorem selectedVectorLower {b : I} (o : sys.Occ) (h : lt b (sys.tag o)) (x : Term) (t : ClassTree wf b)
    (r : STree wf sys b t x)
    (copyLower : ∀ v,Silent x v→Value v→STree wf sys b t v→∀ k (hk : NumRep (sys.label b) k),
      SLocal wf sys b (sys.child o b h k hk) t (rawWApply (.app (rawVectorBank (g:=g) v) k) (sys.package (sys.child o b h k hk)))) :
    SLocal wf sys b o t (.app (vectorFn (g:=g) (Δ:=[]) (Γ:=[])).term x) := by
  obtain ⟨v,e,hv,k⟩ := (streeEq wf sys b t x).mp r
  have ne : sys.tag o≠b := by intro e; subst b; exact wf.irrefl.irrefl _ h
  rw [slocalEq wf sys]
  refine ⟨rawVector (g:=g) v,silentTrans (silentAppR e (.lam _ _)) (vectorFnSilent v hv),rawVectorValue v,?_⟩
  simp only [ne,ite_false,h,dite_true]
  intro j hj
  have hr := copyLower v e hv ((streeEq wf sys b t v).mpr ⟨v,.refl _,hv,k⟩) j hj
  exact slocalPrefix wf sys b (sys.child o b h j hj) t (rawWApplyPrefix (silentAppL (rawVectorBankProject v hv) j)) hr

#print axioms selectedVectorRoot
#print axioms selectedVectorLower
end Abstract
end NativeLongAsk.IterativeCollapseTerms
