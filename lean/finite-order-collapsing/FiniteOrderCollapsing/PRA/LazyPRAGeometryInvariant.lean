import FiniteOrderCollapsing.PRA.LazyPRAModelMap
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M]

def kBoundaryPR : PR 1 :=
  let k : PR 1 := .proj 0
  let rem := sub (field 1 k) (field 2 k)
  dispatch (field 0 k) 0 [
    slotAt .zero 0,slotAt (field 3 k) 3,slotAt (field 2 k) 1,
    slotPR (field 4 k) (add rem rem) (field 5 k)]

def geoBelowPR {k : Nat} (p q : PR k) := two LazyPRCompare.belowPR (one (mapAllPR tagPR) p) (one (mapAllPR tagPR) q)
def geoBitPR {k : Nat} (p q : PR k) := bitEq (geoBelowPR p q) (numPR 1)
def checkSelf {k : Nat} (t n : Nat) (p : PR k) :=
  bitEq p (mkPR t ((List.range n).map fun i => field (i+1) p))

def geoArgPR : PR 2 :=
  let k : PR 2 := .proj 0
  let parent := field 5 k
  guardAll [checkSelf 1 5 k,
    geoBitPR (one kBoundaryPR parent) (field 3 k),bitEq (PRCourse.prev parent) (numPR 1)] (numPR 1)
def geoFnPR : PR 2 :=
  let k : PR 2 := .proj 0
  let parent := field 4 k
  guardAll [checkSelf 2 4 k,
    geoBitPR (one kBoundaryPR parent) (field 2 k),bitEq (PRCourse.prev parent) (numPR 1)] (numPR 1)
def geoMorePR : PR 2 :=
  let k : PR 2 := .proj 0
  let parent := field 7 k
  guardAll [checkSelf 3 7 k,bitLe (field 2 k) (field 1 k),
    geoBitPR (one kBoundaryPR parent) (field 4 k),bitEq (PRCourse.prev parent) (numPR 1)] (numPR 1)
def geoKStep : PR 2 :=
  dispatch (field 0 (.proj 0 : PR 2)) 0 [checkSelf 0 0 (.proj 0),geoArgPR,geoFnPR,geoMorePR]

def geoKPR := PRCourse.course geoKStep

def geoEvalPR : PR 1 :=
  let s : PR 1 := .proj 0
  let k := field 5 s
  guardAll [checkSelf 0 5 s,bitEq (one geoKPR k) (numPR 1),geoBitPR (one kBoundaryPR k) (field 3 s)] (numPR 1)
def geoCallPR : PR 1 :=
  let s : PR 1 := .proj 0
  let k := field 6 s
  guardAll [checkSelf 1 6 s,bitEq (one geoKPR k) (numPR 1),geoBitPR (one kBoundaryPR k) (field 3 s)] (numPR 1)
def geoRetPR : PR 1 :=
  let s : PR 1 := .proj 0
  let k := field 2 s
  guardAll [checkSelf 2 2 s,bitEq (one geoKPR k) (numPR 1)] (numPR 1)
def geoShadowPR : PR 1 := dispatch (field 0 (.proj 0)) 0 [geoEvalPR,geoCallPR,geoRetPR]

def boundaryM (k : M) := at1 kBoundaryPR k
def geoKM (k : M) := at1 geoKPR k
def geoShadowM (s : M) := at1 geoShadowPR s

theorem guardOneE {k : Nat} (checks : List (PR k)) (xs : Fin k → M) :
    Aperture.PRA.eval (guardAll checks (numPR 1)) xs=O ↔ ∀ p∈checks, Aperture.PRA.eval p xs≠Z := by
  induction checks with
  | nil => simp [guardAll,numPRE,lit,O]
  | cons a l ih =>
    unfold guardAll
    rw [List.foldr_cons,chooseE,Equations.zero]
    change cond (Aperture.PRA.eval a xs) Z (Aperture.PRA.eval (guardAll l (numPR 1)) xs)=O ↔ _
    by_cases h : Aperture.PRA.eval a xs=Z
    · rw [h,condZ]
      constructor
      · intro he; exact False.elim (Equations.nz _ he.symm)
      · intro he; exact False.elim ((he a (by simp)) h)
    · rw [condNZ h,ih]
      simp [h]

theorem checkSelfE {k : Nat} (tag n : Nat) (p : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (checkSelf tag n p) xs =
      if Aperture.PRA.eval p xs=nodeM tag ((List.range n).map fun i => fieldM (i+1) (Aperture.PRA.eval p xs)) then O else Z := by
  rw [checkSelf,bitEqE,mkPRE]
  simp only [List.map_map,Function.comp_def,fieldE']

theorem bitNonzero (a : Prop) [Decidable a] :
    (if a then (O:M) else Z)≠Z ↔ a := by
  split
  · rename_i h; exact iff_of_true (Equations.nz _) h
  · rename_i h; exact iff_of_false (fun g => g rfl) h

theorem bitOne (a : Prop) [Decidable a] :
    (if a then (O:M) else Z)=O ↔ a := by
  split
  · rename_i h; exact iff_of_true rfl h
  · rename_i h; exact iff_of_false (fun g => Equations.nz _ g.symm) h

theorem geoBelowE {k : Nat} (p q : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (geoBelowPR p q) xs=
      LazyPRCompare.belowM (tagsM (Aperture.PRA.eval p xs)) (tagsM (Aperture.PRA.eval q xs)) := by
  rw [geoBelowPR,twoE,oneE,oneE]
  rfl

theorem geoBitNonzero {k : Nat} (p q : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (geoBitPR p q) xs≠Z ↔ geoBelowM (Aperture.PRA.eval p xs) (Aperture.PRA.eval q xs) := by
  rw [geoBitPR,bitEqE,geoBelowE,numPRE]
  exact bitNonzero _

theorem slotE {k : Nat} (p i r : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (slotPR p i r) xs = prefixSlotM (Aperture.PRA.eval p xs) (Aperture.PRA.eval i xs) (Aperture.PRA.eval r xs) := by
  rw [slotPR,twoE,packE,List.map_cons,List.map_nil,mkPRE,List.map_cons,List.map_cons,List.map_nil]
  rfl

theorem zeroReceiptE {k : Nat} (xs : Fin k → M) :
    Aperture.PRA.eval zeroReceiptPR xs=zeroReceiptM := by
  rw [zeroReceiptPR,mkPRE,List.map_cons,List.map_cons,List.map_nil,Equations.zero]
  rfl

theorem slotAtE {k : Nat} (p : PR k) (i : Nat) (xs : Fin k → M) :
    Aperture.PRA.eval (slotAt p i) xs=prefixSlotM (Aperture.PRA.eval p xs) (lit i) zeroReceiptM := by
  rw [slotAt,slotE,numPRE,zeroReceiptE]

theorem boundaryEqM (k : M) :
    boundaryM k=selectM (fieldM 0 k) 0 [
      prefixSlotM Z (lit 0) zeroReceiptM,
      prefixSlotM (fieldM 3 k) (lit 3) zeroReceiptM,
      prefixSlotM (fieldM 2 k) (lit 1) zeroReceiptM,
      prefixSlotM (fieldM 4 k) ((fieldM 1 k⊖ₚ fieldM 2 k)⊕ₚ(fieldM 1 k⊖ₚ fieldM 2 k)) (fieldM 5 k)] := by
  unfold boundaryM at1 kBoundaryPR
  simp only [dispatchAllE,List.map_cons,List.map_nil,slotAtE,slotE,subE,addE,fieldE',
    Equations.proj,Equations.zero,push,Fin.cases_zero]

theorem boundaryDone : boundaryM (nodeM 0 [])=prefixSlotM Z (lit 0) (zeroReceiptM:M) := by
  rw [boundaryEqM]
  simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,eq_self,ite_true]
theorem boundaryArg (x env p post k : M) :
    boundaryM (nodeM 1 [x,env,p,post,k])=prefixSlotM p (lit 3) zeroReceiptM := by
  rw [boundaryEqM]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,litEqIff,Nat.one_ne_zero,ite_false,ite_true,eq_self]
theorem boundaryFn (f p post k : M) :
    boundaryM (nodeM 2 [f,p,post,k])=prefixSlotM p (lit 1) zeroReceiptM := by
  rw [boundaryEqM]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,ite_false,ite_true,eq_self]
theorem boundaryMore (n j f p r post k : M) :
    boundaryM (nodeM 3 [n,j,f,p,r,post,k])=prefixSlotM p ((n⊖ₚ j)⊕ₚ(n⊖ₚ j)) r := by
  rw [boundaryEqM]
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,litEqIff,
    show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,ite_false,ite_true,eq_self]

theorem geoArgE (k tab : M) :
    at2 geoArgPR k tab=O ↔
      k=nodeM 1 [fieldM 1 k,fieldM 2 k,fieldM 3 k,fieldM 4 k,fieldM 5 k] ∧
      geoBelowM (boundaryM (fieldM 5 k)) (fieldM 3 k) ∧ at2 (PRCourse.prev (field 5 (.proj 0))) k tab=O := by
  unfold at2 geoArgPR
  rw [guardOneE]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  rw [checkSelfE,bitNonzero,geoBitNonzero,bitEqE,bitNonzero]
  simp only [Equations.proj,push,Fin.cases_zero,oneE,fieldE',numPRE]
  rfl

theorem geoFnE (k tab : M) :
    at2 geoFnPR k tab=O ↔
      k=nodeM 2 [fieldM 1 k,fieldM 2 k,fieldM 3 k,fieldM 4 k] ∧
      geoBelowM (boundaryM (fieldM 4 k)) (fieldM 2 k) ∧ at2 (PRCourse.prev (field 4 (.proj 0))) k tab=O := by
  unfold at2 geoFnPR
  rw [guardOneE]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  rw [checkSelfE,bitNonzero,geoBitNonzero,bitEqE,bitNonzero]
  simp only [Equations.proj,push,Fin.cases_zero,oneE,fieldE',numPRE]
  rfl

theorem geoMoreE (k tab : M) :
    at2 geoMorePR k tab=O ↔
      k=nodeM 3 [fieldM 1 k,fieldM 2 k,fieldM 3 k,fieldM 4 k,fieldM 5 k,fieldM 6 k,fieldM 7 k] ∧
      fieldM 2 k≤ₚ fieldM 1 k ∧ geoBelowM (boundaryM (fieldM 7 k)) (fieldM 4 k) ∧ at2 (PRCourse.prev (field 7 (.proj 0))) k tab=O := by
  unfold at2 geoMorePR
  rw [guardOneE]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  rw [checkSelfE,bitNonzero,bitLeE,bitNonzero,geoBitNonzero,bitEqE,bitNonzero]
  simp only [Equations.proj,push,Fin.cases_zero,oneE,fieldE',numPRE]
  rfl

theorem geoKSelect (k tab : M) :
    at2 geoKStep k tab=selectM (fieldM 0 k) 0 [
      if k=nodeM 0 [] then O else Z,
      at2 geoArgPR k tab,at2 geoFnPR k tab,at2 geoMorePR k tab] := by
  unfold at2 geoKStep
  rw [dispatchAllE]
  simp only [List.map_cons,List.map_nil,checkSelfE,fieldE',Equations.proj,push,Fin.cases_zero]
  rfl

inductive GeoKView : M → Prop where
  | done : GeoKView (nodeM 0 [])
  | arg (x env p post k : M) : geoBelowM (boundaryM k) p → geoKM k=O →
      GeoKView (nodeM 1 [x,env,p,post,k])
  | fn (f p post k : M) : geoBelowM (boundaryM k) p → geoKM k=O →
      GeoKView (nodeM 2 [f,p,post,k])
  | more (n j f p r post k : M) : j≤ₚ n → geoBelowM (boundaryM k) p → geoKM k=O →
      GeoKView (nodeM 3 [n,j,f,p,r,post,k])

theorem geoKInv (k : M) (h : geoKM k=O) : GeoKView k := by
  change PRCourse.courseM geoKStep k=O at h
  rw [PRCourse.courseEqM,geoKSelect] at h
  simp only [selectM] at h
  by_cases h0 : fieldM 0 k=lit 0
  · simp only [h0,ite_true] at h
    have he := (bitOne _).mp h
    rw [he];exact .done
  · simp only [h0,ite_false] at h
    by_cases h1 : fieldM 0 k=lit 1
    · simp only [h1,ite_true] at h
      obtain ⟨hs,hg,hp⟩ := (geoArgE _ _).mp h
      have hv : geoKM (fieldM 5 k)=O := by
        have he := congrArg (fun x => at2 (PRCourse.prev (field 5 (.proj 0))) x (PRCourse.tableM geoKStep x)) hs
        rw [hp,modelPrevNode geoKStep 1 [fieldM 1 k,fieldM 2 k,fieldM 3 k,fieldM 4 k,fieldM 5 k] 5 (fieldM 5 k) rfl] at he
        exact he.symm
      exact hs ▸ .arg _ _ _ _ _ hg hv
    · simp only [h1,ite_false] at h
      by_cases h2 : fieldM 0 k=lit 2
      · simp only [h2,ite_true] at h
        obtain ⟨hs,hg,hp⟩ := (geoFnE _ _).mp h
        have hv : geoKM (fieldM 4 k)=O := by
          have he := congrArg (fun x => at2 (PRCourse.prev (field 4 (.proj 0))) x (PRCourse.tableM geoKStep x)) hs
          rw [hp,modelPrevNode geoKStep 2 [fieldM 1 k,fieldM 2 k,fieldM 3 k,fieldM 4 k] 4 (fieldM 4 k) rfl] at he
          exact he.symm
        exact hs ▸ .fn _ _ _ _ hg hv
      · simp only [h2,ite_false] at h
        by_cases h3 : fieldM 0 k=lit 3
        · simp only [h3,ite_true] at h
          obtain ⟨hs,hj,hg,hp⟩ := (geoMoreE _ _).mp h
          have hv : geoKM (fieldM 7 k)=O := by
            have he := congrArg (fun x => at2 (PRCourse.prev (field 7 (.proj 0))) x (PRCourse.tableM geoKStep x)) hs
            rw [hp,modelPrevNode geoKStep 3 [fieldM 1 k,fieldM 2 k,fieldM 3 k,fieldM 4 k,fieldM 5 k,fieldM 6 k,fieldM 7 k] 7 (fieldM 7 k) rfl] at he
            exact he.symm
          exact hs ▸ .more _ _ _ _ _ _ _ hj hg hv
        · simp only [h3,ite_false] at h
          exact False.elim (Equations.nz _ h.symm)

theorem geoKBuild {k : M} (h : GeoKView k) : geoKM k=O := by
  change PRCourse.courseM geoKStep k=O
  rw [PRCourse.courseEqM,geoKSelect]
  cases h with
  | done =>
    simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,eq_self,ite_true]
  | arg x env p post k hg hk =>
    simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,Nat.one_ne_zero,ite_false,ite_true,eq_self]
    apply (geoArgE _ _).mpr
    simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    exact ⟨trivial,hg,(modelPrevNode geoKStep 1 [x,env,p,post,k] 5 k rfl).trans hk⟩
  | fn f p post k hg hk =>
    simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,ite_false,ite_true,eq_self]
    apply (geoFnE _ _).mpr
    simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    exact ⟨trivial,hg,(modelPrevNode geoKStep 2 [f,p,post,k] 4 k rfl).trans hk⟩
  | more n j f p r post k hj hg hk =>
    simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,ite_false,ite_true,eq_self]
    apply (geoMoreE _ _).mpr
    simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    exact ⟨trivial,hj,hg,(modelPrevNode geoKStep 3 [n,j,f,p,r,post,k] 7 k rfl).trans hk⟩

theorem geoEvalE (s : M) :
    at1 geoEvalPR s=O ↔
      s=nodeM 0 [fieldM 1 s,fieldM 2 s,fieldM 3 s,fieldM 4 s,fieldM 5 s] ∧
      geoKM (fieldM 5 s)=O ∧ geoBelowM (boundaryM (fieldM 5 s)) (fieldM 3 s) := by
  unfold at1 geoEvalPR
  rw [guardOneE]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  rw [checkSelfE,bitNonzero,bitEqE,bitNonzero,geoBitNonzero]
  simp only [Equations.proj,push,Fin.cases_zero,oneE,fieldE',numPRE]
  rfl

theorem geoCallE (s : M) :
    at1 geoCallPR s=O ↔
      s=nodeM 1 [fieldM 1 s,fieldM 2 s,fieldM 3 s,fieldM 4 s,fieldM 5 s,fieldM 6 s] ∧
      geoKM (fieldM 6 s)=O ∧ geoBelowM (boundaryM (fieldM 6 s)) (fieldM 3 s) := by
  unfold at1 geoCallPR
  rw [guardOneE]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  rw [checkSelfE,bitNonzero,bitEqE,bitNonzero,geoBitNonzero]
  simp only [Equations.proj,push,Fin.cases_zero,oneE,fieldE',numPRE]
  rfl

theorem geoRetE (s : M) :
    at1 geoRetPR s=O ↔ s=nodeM 2 [fieldM 1 s,fieldM 2 s] ∧ geoKM (fieldM 2 s)=O := by
  unfold at1 geoRetPR
  rw [guardOneE]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  rw [checkSelfE,bitNonzero,bitEqE,bitNonzero]
  simp only [Equations.proj,push,Fin.cases_zero,oneE,fieldE',numPRE]
  rfl

theorem geoShadowSelect (s : M) :
    geoShadowM s=selectM (fieldM 0 s) 0 [at1 geoEvalPR s,at1 geoCallPR s,at1 geoRetPR s] := by
  unfold geoShadowM at1 geoShadowPR
  rw [dispatchAllE]
  simp only [List.map_cons,List.map_nil,fieldE',Equations.proj,push,Fin.cases_zero]

inductive GeoShadowView : M → Prop where
  | eval (e env p post k : M) : geoKM k=O → geoBelowM (boundaryM k) p →
      GeoShadowView (nodeM 0 [e,env,p,post,k])
  | call (f x p r post k : M) : geoKM k=O → geoBelowM (boundaryM k) p →
      GeoShadowView (nodeM 1 [f,x,p,r,post,k])
  | ret (a k : M) : geoKM k=O → GeoShadowView (nodeM 2 [a,k])

theorem geoShadowInv (s : M) (h : geoShadowM s=O) : GeoShadowView s := by
  rw [geoShadowSelect] at h
  simp only [selectM] at h
  by_cases h0 : fieldM 0 s=lit 0
  · simp only [h0,ite_true] at h
    obtain ⟨hs,hk,hp⟩ := (geoEvalE _).mp h
    exact hs ▸ .eval _ _ _ _ _ hk hp
  · simp only [h0,ite_false] at h
    by_cases h1 : fieldM 0 s=lit 1
    · simp only [h1,ite_true] at h
      obtain ⟨hs,hk,hp⟩ := (geoCallE _).mp h
      exact hs ▸ .call _ _ _ _ _ _ hk hp
    · simp only [h1,ite_false] at h
      by_cases h2 : fieldM 0 s=lit 2
      · simp only [h2,ite_true] at h
        obtain ⟨hs,hk⟩ := (geoRetE _).mp h
        exact hs ▸ .ret _ _ hk
      · simp only [h2,ite_false] at h
        exact False.elim (Equations.nz _ h.symm)

theorem geoShadowBuild {s : M} (h : GeoShadowView s) : geoShadowM s=O := by
  rw [geoShadowSelect]
  cases h with
  | eval e env p post k hk hp =>
    simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,eq_self,ite_true]
    apply (geoEvalE _).mpr
    simp only [fieldNodeListM,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
    exact ⟨trivial,hk,hp⟩
  | call f x p r post k hk hp =>
    simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,Nat.one_ne_zero,ite_false,ite_true,eq_self]
    apply (geoCallE _).mpr
    simp only [fieldNodeListM,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
    exact ⟨trivial,hk,hp⟩
  | ret a k hk =>
    simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,ite_false,ite_true,eq_self]
    apply (geoRetE _).mpr
    simp only [fieldNodeListM,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
    exact ⟨trivial,hk⟩

#print axioms geoShadowBuild
#print axioms geoShadowInv
#print axioms geoKBuild
#print axioms geoKInv
#print axioms boundaryMore
end
end FiniteTrace.LazyNumeric

