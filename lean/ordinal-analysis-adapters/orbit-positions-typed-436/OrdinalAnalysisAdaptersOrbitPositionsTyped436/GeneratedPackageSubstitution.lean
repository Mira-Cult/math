import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedRootExtract
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IndexTermSubstitution
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.VectorCopyInduction
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedSeedField
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawNodeFoldTerm
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawChildExtract
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping
open NativeQuery.NativeSelectedSemantics NativeLazyReceipt
open Abstract
variable {g : Nat} {Δ : List Kind} {Γ Γ' : List Ty}

def rawExtractFn (v c a child : Term) : Term :=
  .lam CN (.lam PL (rawExtractBody v c a
    (rawChildExtract (.app (child.ren (·+2)) (.var 1)) (.var 1) (.var 0))))

theorem nodeExtractTerm (v : Tm g Δ Γ ValidTy) (c : Tm g Δ Γ BeforeTy)
    (a : Tm g Δ Γ CN) (r : Tm g Δ Γ J) (s : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy) :
    (nodeFields v c a r s child).extract.term=rawExtractFn v.term c.term a.term child.term := by
  unfold rawExtractFn
  change Term.lam CN (Term.lam PL (rawChooseLazy L
    (.app (((rawContainsFn v.term c.term a.term).ren (·+1)).ren (·+1)) (.var 1)) rawLZero
    (rawChooseLazy L (rawEqZero (.var 1) ((a.term.ren (·+1)).ren (·+1))) (rawTop (.var 0))
      (childExtract ((weakenPrefix child [PL,CN]).app ((Tm.var 0 rfl (cnGraded _ _) : Tm g Δ (CN::Γ) CN).weak PL))
        ((Tm.var 0 rfl (cnGraded _ _) : Tm g Δ (CN::Γ) CN).weak PL) (Tm.var 0 rfl (PLG _ _))).term))) = _
  simp only [rawChildExtractTerm,weakenPrefix,Tm.weak,Tm.rename,Tm.var,Tm.app,termRen_comp,rawExtractBody]
  rfl

theorem rawExtractFnSub (v c a child : Term) (s : Nat→Term) :
    (rawExtractFn v c a child).sub s=rawExtractFn (v.sub s) (c.sub s) (a.sub s) (child.sub s) := by
  unfold rawExtractFn
  rw [rawExtractBodySub]
  simp only [rawChildExtractSub,Term.sub]
  change Term.lam CN (Term.lam PL (rawExtractBody _ _ _
    (rawChildExtract (.app ((child.ren (·+2)).sub (liftEnv 2 s)) (.var 1)) (.var 1) (.var 0)))) = _
  rw [shiftedSub]

theorem closedFieldsTransport {s : Nat→Term} :
    [(lZero (g:=g) (Δ:=Δ) (Γ:=Γ)).term,
      (lSuccFn (g:=g) (Δ:=Δ) (Γ:=Γ)).term,
      (lNumFn (g:=g) (Δ:=Δ) (Γ:=Γ)).term,
      (lAddFn (g:=g) (Δ:=Δ) (Γ:=Γ)).term,
      (nodeHighFn (g:=g) (Δ:=Δ) (Γ:=Γ)).term,
      (vectorFn (g:=g) (Δ:=Δ) (Γ:=Γ)).term].map (fun t=>t.sub s) =
    [(lZero (g:=g) (Δ:=Δ) (Γ:=Γ')).term,
      (lSuccFn (g:=g) (Δ:=Δ) (Γ:=Γ')).term,
      (lNumFn (g:=g) (Δ:=Δ) (Γ:=Γ')).term,
      (lAddFn (g:=g) (Δ:=Δ) (Γ:=Γ')).term,
      (nodeHighFn (g:=g) (Δ:=Δ) (Γ:=Γ')).term,
      (vectorFn (g:=g) (Δ:=Δ) (Γ:=Γ')).term] := by
  simp only [List.map_cons,List.map_nil,rawVectorFnAnyCtx,rawNodeHighFnTerm]
  have h0 : (lZero (g:=g) (Δ:=Δ) (Γ:=Γ)).term=(lZero (g:=g) (Δ:=[]) (Γ:=[])).term:=rfl
  have h1 : (lSuccFn (g:=g) (Δ:=Δ) (Γ:=Γ)).term=(lSuccFn (g:=g) (Δ:=[]) (Γ:=[])).term:=rfl
  have h2 : (lNumFn (g:=g) (Δ:=Δ) (Γ:=Γ)).term=(lNumFn (g:=g) (Δ:=[]) (Γ:=[])).term:=rfl
  have h3 : (lAddFn (g:=g) (Δ:=Δ) (Γ:=Γ)).term=(lAddFn (g:=g) (Δ:=[]) (Γ:=[])).term:=rfl
  have h4 := closedTmSub (nodeHighFn (g:=g) (Δ:=[]) (Γ:=[])) s
  rw [rawNodeHighFnTerm] at h4
  rw [h0,h1,h2,h3,h4]
  simp only [closedTmSub]
  rfl

theorem nodePackageNaturality (σ : Nat→Term)
    (v : Tm g Δ Γ ValidTy) (c : Tm g Δ Γ BeforeTy)
    (a : Tm g Δ Γ CN) (r : Tm g Δ Γ J) (s : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy)
    (v' : Tm g Δ Γ' ValidTy) (c' : Tm g Δ Γ' BeforeTy)
    (a' : Tm g Δ Γ' CN) (r' : Tm g Δ Γ' J) (s' : Tm g Δ Γ' L) (child' : Tm g Δ Γ' ChildTy)
    (hv : v.term.sub σ=v'.term) (hc : c.term.sub σ=c'.term) (ha : a.term.sub σ=a'.term)
    (hr : r.term.sub σ=r'.term) (hs : s.term.sub σ=s'.term) (hf : child.term.sub σ=child'.term) :
    (nodePackage v c a r s child).term.sub σ=(nodePackage v' c' a' r' s' child').term := by
  rw [nodePackageRaw,rawUPackSub,nodePackageRaw,nodeFieldsRaw,nodeFieldsRaw,rawRecordSub]
  -- Expose only the list of fields, not the Church implementations.
  simp only [Package.values,Values.terms,List.map_cons,List.map_nil,nodeContainsTerm,nodeIndexTerm,nodeSeedTerm,nodeExtractTerm]
  simp only [rawContainsFnSub,rawIndexFnSub,rawSeedFnSub,rawExtractFnSub,hv,hc,ha,hr,hs,hf]
  change rawUPack (rawRecord (MFields PL L)
    [a.term.sub σ, rawContainsFn v'.term c'.term a'.term, rawIndexFn v'.term c'.term a'.term r'.term child'.term,
     (lZero (g:=g) (Δ:=Δ) (Γ:=Γ)).term.sub σ,(lSuccFn (g:=g) (Δ:=Δ) (Γ:=Γ)).term.sub σ,
     (lNumFn (g:=g) (Δ:=Δ) (Γ:=Γ)).term.sub σ,(lAddFn (g:=g) (Δ:=Δ) (Γ:=Γ)).term.sub σ,
     (nodeFold child).term.sub σ,(nodeHighFn (g:=g) (Δ:=Δ) (Γ:=Γ)).term.sub σ,
     (vectorFn (g:=g) (Δ:=Δ) (Γ:=Γ)).term.sub σ,rawExtractFn v'.term c'.term a'.term child'.term,
     rawSeedFn v'.term c'.term a'.term s'.term child'.term]) =
    rawUPack (rawRecord (MFields PL L)
    [a'.term, rawContainsFn v'.term c'.term a'.term, rawIndexFn v'.term c'.term a'.term r'.term child'.term,
     (lZero (g:=g) (Δ:=Δ) (Γ:=Γ')).term,(lSuccFn (g:=g) (Δ:=Δ) (Γ:=Γ')).term,
     (lNumFn (g:=g) (Δ:=Δ) (Γ:=Γ')).term,(lAddFn (g:=g) (Δ:=Δ) (Γ:=Γ')).term,
     (nodeFold child').term,(nodeHighFn (g:=g) (Δ:=Δ) (Γ:=Γ')).term,
     (vectorFn (g:=g) (Δ:=Δ) (Γ:=Γ')).term,rawExtractFn v'.term c'.term a'.term child'.term,
     rawSeedFn v'.term c'.term a'.term s'.term child'.term])
  simp only [ha,rawNodeFoldTerm,rawNodeFoldSub,hf]
  have h:=closedFieldsTransport (g:=g) (Δ:=Δ) (Γ:=Γ) (Γ':=Γ') (s:=σ)
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at h
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2]

#print axioms nodePackageNaturality
end NativeLongAsk.IterativeCollapseTerms
