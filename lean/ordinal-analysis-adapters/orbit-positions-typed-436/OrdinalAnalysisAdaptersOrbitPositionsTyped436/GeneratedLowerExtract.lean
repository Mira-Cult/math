import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawChildExtract
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderFormation OrderGradedTyping NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed (MaskRep CmpRep)
open Abstract

theorem rawExtractLowerRun (v c a child k p kv pv : Term) (P : Nat→Nat) (R : Nat→Nat→Nat) (i j : Nat)
    (hp : MaskRep P v) (hr : CmpRep R c) (ha : NumRep i a) (hc : containsValue P R i j≠0) (hne : j≠i)
    (ke : Silent k kv) (kn : NumValue j kv) (pe : Silent p pv) (vp : Value pv) :
    Silent (.app (.app (.lam CN (.lam PL (rawExtractBody v c a (rawChildExtract (.app (child.ren (·+2)) (.var 1)) (.var 1) (.var 0))))) k) p)
      (rawChildExtract (.app child kv) kv pv) := by
  refine silentTrans (telescopePending [CN,PL] [k,p] [kv,pv] _ rfl (.cons ke kn.1 (.cons pe vp .nil))) ?_
  simp only [rawChooseSub,rawEqZeroSub,rawChildExtractSub,rawTop,rawProjectSub [.arr CN W,L] L 0 _ _ (by decide),Term.sub,termSubRen]
  have eq : (fun i=>env [kv,pv].reverse (i+2))=Term.var:=rfl
  rw [eq,termSubId,termSubId]
  have h0 : rawLZero.sub (env [kv,pv].reverse)=rawLZero:=closedTmSub (lZero (g:=0) (Δ:=[]) (Γ:=[])) _
  rw [h0]
  have h1:=rawContainsFnRep v c a P R i hp hr ha j kv ⟨kv,.refl _,kn⟩
  refine silentTrans (rawChooseLazyRun L _ _ _ h1) ?_
  rw [ite_eq_right hc]
  have h2:=rawEqZeroRep kv a ⟨kv,.refl _,kn⟩ ha
  simp only [hne,ite_false] at h2
  rw [termSubId]
  exact rawChooseLazyRun L _ _ _ h2

theorem nodeExtractLowerLiteral {g a : Nat} {P : Nat→Nat} {R : Nat→Nat→Nat} {m child : Term}
    (h : NodeOrigin g a P R m child) (b : Nat) (hc : containsValue P R a b≠0) (hne : b≠a)
    (k p kv pv : Term) (ke : Silent k kv) (kn : NumValue b kv) (pe : Silent p pv) (hp : Value pv) :
    Silent (.app (.app (fieldAt (arrows [CN,PL] L) 1 m) k) p) (rawChildExtract (.app child kv) kv pv) := by
  cases h with
  | intro v c tag root seed child σ hv ht hP hR =>
    refine silentTrans (silentAppL (silentAppL (nodeExtractField v c tag root seed child σ hv) k) p) ?_
    rw [rawExtractShapeExact,rawExtractBodySub]
    simp only [rawChildExtractSub,Term.sub]
    change Silent (.app (.app (.lam CN (.lam PL (rawExtractBody (v.term.sub σ) (c.term.sub σ) (tag.term.sub σ)
      (rawChildExtract (.app ((child.term.ren (·+2)).sub (liftEnv 2 σ)) (.var 1)) (.var 1) (.var 0))))) k) p) _
    rw [shiftedSub]
    exact rawExtractLowerRun _ _ _ _ k p kv pv P R a b hP hR ht hc hne ke kn pe hp

#print axioms nodeExtractLowerLiteral
end NativeLongAsk.IterativeCollapseTerms
