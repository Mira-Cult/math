import FiniteOrderCollapsing.PRA.LazyPRAGeometryStep
set_option linter.unusedSimpArgs false
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows PRALogic.ModelAutomation
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M] {k : Nat}
def tagsOfM (p : M) := at1 tagsPR p
def literalMarkM (s : M) := at1 literalMarkerPR s
def evalMarkPrefixM (e p : M) := if fieldM 0 e=lit 2 then prefixSlotM p (lit 5) zeroReceiptM else p
def callMarkPrefixM (f x p r : M) :=
  let o := openM f x r
  let w := fieldM 1 o
  let r' := fieldM 3 o
  let p' := appendM p (fieldM 4 o)
  let n := fieldM 1 w
  selectM (fieldM 0 w) 0 [p',prefixSlotM p' (lit 1) r',prefixSlotM p' (S (n⊕ₚ n)) r']

theorem finalCodeE (xs : Fin k → M) : Aperture.PRA.eval finalCodePR xs=posM (prefixSlotM Z (lit 0) zeroReceiptM) zeroReceiptM := by
  rw [finalCodePR,posE,packE,List.map_cons,List.map_nil,mkPRE,List.map_cons,List.map_cons,List.map_nil,Equations.zero,zeroReceiptE]
  unfold prefixSlotM
  rw [appendNilM]
  rfl
theorem tagsOfE (x : M) : tagsOfM x=tagsM (fieldM 1 x) := by
  unfold tagsOfM tagsM at1 tagsPR
  rw [oneE,fieldE',Equations.proj,push,Fin.cases_zero]
  rfl
theorem tagsOfPos (p r : M) : tagsOfM (posM p r)=tagsM p := by
  rw [tagsOfE,posM,fieldNodeListM];rfl

theorem literalMarkE (s : M) : literalMarkM s =
    if fieldM 0 s=lit 2 then
      if fieldM 0 (fieldM 2 s)=lit 0 then posM (prefixSlotM Z (lit 0) zeroReceiptM) zeroReceiptM else at1 markerPR s
    else at1 markerPR s := by
  unfold literalMarkM at1 literalMarkerPR
  rw [twoE,finalCodeE]
  unfold at2 markerWithStopPR
  simp only [eqIfE',numPRE,fieldE',Equations.proj,push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ,oneE]
  rfl

theorem markerTagsE (s : M) : markerTagsM s=tagsOfM (literalMarkM s) := by
  unfold markerTagsM literalTagsPR at1
  rw [oneE];rfl

theorem markEvalM (e env p post l : M) : markerTagsM (evalStateM e env p post l)=tagsM (evalMarkPrefixM e p) := by
  rw [markerTagsE,literalMarkE]
  simp only [evalStateM,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,litEqIff,show 0≠2 by decide,ite_false]
  unfold at1 markerPR
  simp only [dispatchAllE,fieldE',Equations.proj,push,Fin.cases_zero,fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,eq_self,ite_true,List.map_cons,List.map_nil]
  unfold markerEvalPR evalMarkPrefixM
  rw [posE,eqIfE',numPRE,slotAtE]
  simp only [fieldE',Equations.proj,push,Fin.cases_zero,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,zeroReceiptE,tagsOfPos]

theorem fieldZeroM (i : Nat) : fieldM i (Z:M)=Z := by
  rw [show (Z:M)=(modelCodec : RecordCodec M).pack [] from rfl,fieldPackListM]
  cases i <;> rfl

omit [Model M] in
theorem selectMapZero (f : M → M) (h : f Z=Z) (t : M) (i : Nat) (xs : List M) :
    f (selectM t i xs)=selectM t i (xs.map f) := by
  induction xs generalizing i with
  | nil => exact h
  | cons a as ih => simp only [selectM,List.map_cons];split <;> simp_all

theorem markCallM (f x p r post l : M) : markerTagsM (callStateM f x p r post l)=tagsM (callMarkPrefixM f x p r) := by
  rw [markerTagsE,literalMarkE]
  simp only [callStateM,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,litEqIff,show 1≠2 by decide,ite_false]
  unfold at1 markerPR
  simp only [dispatchAllE,fieldE',Equations.proj,push,Fin.cases_zero,fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,Nat.one_ne_zero,ite_false,ite_true,eq_self,List.map_cons,List.map_nil]
  unfold markerCallPR callMarkPrefixM
  simp only [dispatchAllE,posE,slotE,numPRE,zeroReceiptE,fieldE',Equations.proj,push,Fin.cases_zero,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,List.map_cons,List.map_nil,twoE,threeE,oneE,incE,addE]
  change tagsOfM (selectM _ _ _) = tagsM (selectM _ _ _)
  rw [selectMapZero tagsOfM (by rw [tagsOfE,fieldZeroM,tagsM,mapNilM]),selectMapZero tagsM (by rw [tagsM,mapNilM])]
  simp only [List.map_cons,List.map_nil,tagsOfPos]
  rfl

theorem markRetM (a l : M) : markerTagsM (retStateM a l)=tagsM (boundaryM l) := by
  rw [markerTagsE,literalMarkE]
  simp only [retStateM,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,eq_self,ite_true]
  split
  · rename_i h
    rw [tagsOfPos,boundaryEqM,h]
    simp only [selectM,eq_self,ite_true]
  · unfold at1 markerPR
    simp only [dispatchAllE,fieldE',Equations.proj,push,Fin.cases_zero,fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,ite_false,ite_true,eq_self,List.map_cons,List.map_nil]
    unfold markerRetPR
    rw [posE,tagsOfPos,boundaryEqM]
    simp only [dispatchAllE,slotAtE,slotE,numPRE,zeroReceiptE,fieldE',Equations.zero,Equations.proj,push,Fin.cases_zero,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,List.map_cons,List.map_nil,subE,addE]
    
#print axioms markEvalM
#print axioms markCallM
#print axioms markRetM
end
end FiniteTrace.LazyNumeric

