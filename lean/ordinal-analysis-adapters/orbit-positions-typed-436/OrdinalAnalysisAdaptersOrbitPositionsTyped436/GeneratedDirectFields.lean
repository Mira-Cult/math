import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedPackageNodeIndex
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawSelectedLAddition
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
universe u
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

def rawAddFn : Term := .lam L (.lam L (rawLAdd (.var 1) (.var 0)))

theorem nodeZeroField (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy)
    (σ : Nat→Term) (hv : Value (tag.term.sub σ)) :
    Silent (rawProject (MFields PL L) L 8 (nodePayload valid before tag root seed child σ)) rawLZero := by
  unfold nodePayload
  rw [nodeFieldsRaw,rawRecordSub]
  let xs := ((nodeFields valid before tag root seed child).values.terms).map (fun t=>t.sub σ)
  have e:=rawProjectEval (MFields PL L) L 8 xs xs rfl (by decide) (nodeFieldsEvaluated valid before tag root seed child σ hv)
  exact e

theorem nodeSuccField (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy)
    (σ : Nat→Term) (hv : Value (tag.term.sub σ)) :
    Silent (rawProject (MFields PL L) (.arr L L) 7 (nodePayload valid before tag root seed child σ)) rawSuccFn := by
  unfold nodePayload
  rw [nodeFieldsRaw,rawRecordSub]
  let xs := ((nodeFields valid before tag root seed child).values.terms).map (fun t=>t.sub σ)
  have e:=rawProjectEval (MFields PL L) (.arr L L) 7 xs xs rfl (by decide) (nodeFieldsEvaluated valid before tag root seed child σ hv)
  change Silent _ (rawSuccFn.sub σ) at e
  have he : rawSuccFn.sub σ=rawSuccFn:=closedTmSub (lSuccFn (g:=g) (Δ:=[]) (Γ:=[])) σ
  rw [he] at e
  exact e

theorem nodeNumField (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy)
    (σ : Nat→Term) (hv : Value (tag.term.sub σ)) :
    Silent (rawProject (MFields PL L) (.arr (.arr CN L) L) 6 (nodePayload valid before tag root seed child σ)) rawNumFn := by
  unfold nodePayload
  rw [nodeFieldsRaw,rawRecordSub]
  let xs := ((nodeFields valid before tag root seed child).values.terms).map (fun t=>t.sub σ)
  have e:=rawProjectEval (MFields PL L) (.arr (.arr CN L) L) 6 xs xs rfl (by decide) (nodeFieldsEvaluated valid before tag root seed child σ hv)
  change Silent _ (rawNumFn.sub σ) at e
  have he : rawNumFn.sub σ=rawNumFn:=closedTmSub (lNumFn (g:=g) (Δ:=[]) (Γ:=[])) σ
  rw [he] at e
  exact e

theorem nodeAddField (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy)
    (σ : Nat→Term) (hv : Value (tag.term.sub σ)) :
    Silent (rawProject (MFields PL L) (arrows [L,L] L) 5 (nodePayload valid before tag root seed child σ)) rawAddFn := by
  unfold nodePayload
  rw [nodeFieldsRaw,rawRecordSub]
  let xs := ((nodeFields valid before tag root seed child).values.terms).map (fun t=>t.sub σ)
  have e:=rawProjectEval (MFields PL L) (arrows [L,L] L) 5 xs xs rfl (by decide) (nodeFieldsEvaluated valid before tag root seed child σ hv)
  change Silent _ (rawAddFn.sub σ) at e
  have he : rawAddFn.sub σ=rawAddFn:=closedTmSub (lAddFn (g:=g) (Δ:=[]) (Γ:=[])) σ
  rw [he] at e
  exact e

namespace Abstract
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) (sys : RawOccurrences I lt g) [DecidableEq I] [DecidableRel lt]

theorem rawSuccFnRep (b : I) (t : ClassTree wf b) (x : Term) (r : STree wf sys b t x) :
    STree wf sys b (ClassTree.succ wf t) (.app rawSuccFn x) := by
  obtain ⟨v,e,hv,hr⟩:=(streeEq wf sys b t x).mp r
  apply streePrefix wf sys b _ (silentAppR e (.lam _ _))
  have h:=silentBeta L (rawLSucc (.var 0)) hv
  unfold Term.plug at h
  rw [rawLSuccSub] at h
  exact streePrefix wf sys b _ h (srepSucc wf sys b t v ((streeEq wf sys b t v).mpr ⟨v,.refl _,hv,hr⟩))

theorem rawNumFnRep (b : I) (t : Nat→ClassTree wf b) (f : Term) (hv : Value f)
    (r : ∀ n k,NumRep n k→STree wf sys b (t n) (.app f k)) :
    STree wf sys b (ClassTree.num wf t) (.app rawNumFn f) := by
  have h:=silentBeta (.arr CN L) (rawLNum (.var 0)) hv
  unfold Term.plug at h
  rw [rawLNumSub] at h
  exact streePrefix wf sys b _ h (srepNum wf sys b t f r)

theorem rawAddFnRep (b : I) (t u : ClassTree wf b) (x y : Term) (hx : STree wf sys b t x) (hy : STree wf sys b u y) :
    STree wf sys b (ClassTree.add wf t u) (.app (.app rawAddFn x) y) := by
  obtain ⟨v,e,hv,hr⟩:=(streeEq wf sys b t x).mp hx
  obtain ⟨w,f,hw,hs⟩:=(streeEq wf sys b u y).mp hy
  have et:=telescopePending [L,L] [x,y] [v,w] (rawLAdd (.var 1) (.var 0)) rfl (.cons e hv (.cons f hw .nil))
  have en : (rawLAdd (.var 1) (.var 0)).sub (env [v,w].reverse)=rawLAdd v w := by
    unfold rawLAdd
    rw [appsSub]
    have s : rawSuccFn.sub (env [w,v])=rawSuccFn:=closedTmSub (lSuccFn (g:=g) (Δ:=[]) (Γ:=[])) _
    have n : rawNumFn.sub (env [w,v])=rawNumFn:=closedTmSub (lNumFn (g:=g) (Δ:=[]) (Γ:=[])) _
    have h : rawHighFn.sub (env [w,v])=rawHighFn:=closedTmSub (lHighFn (g:=g) (Δ:=[]) (Γ:=[])) _
    rw [show [v,w].reverse=[w,v] by rfl]
    simp only [Term.sub,List.map_cons,List.map_nil,s,n,h]
    rfl
  rw [en] at et
  exact streePrefix wf sys b _ et (selectedAddRep wf sys t u v w
    ((streeEq wf sys b t v).mpr ⟨v,.refl _,hv,hr⟩) ((streeEq wf sys b u w).mpr ⟨w,.refl _,hw,hs⟩))

#print axioms rawAddFnRep
end Abstract
end NativeLongAsk.IterativeCollapseTerms
