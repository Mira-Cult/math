import FiniteOrderCollapsing.PRA.LazyPRAExpressionModel
set_option linter.unusedSimpArgs false
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M]

def semChildPR (i : Nat) (env : Bool) : PR 2 :=
 let x : PR 2 := .proj 0
 let y := field i x
 guardAll [bitLe (inc y) x,bitEq (PRCourse.prev y) (numPR 1),
   if env then bitLe (numPR 4) (field 0 y) else bitLe (field 0 y) (numPR 3)] (numPR 1)

def semClosPR : PR 2 :=
 let w : PR 2 := .proj 0
 let a := field 1 w
 let e := field 2 w
 guardAll [one expressionPR a,bitEq (one widthCode (one majorPR e)) (one pred (one widthPR a))] (numPR 1)
def semJoinPR : PR 2 :=
 let w : PR 2 := .proj 0
 let h := field 1 w
 let i := field 2 w
 let n := field 3 w
 let x := field 4 w
 bitEq (two verifyPR n (mkPR 5 [h,i])) (inc (one majorPR x))
def semBranchPR (t len : Nat) (checks : List (PR 2)) := guardAll (checkSelf t len (.proj 0)::checks) (numPR 1)
def semStepPR : PR 2 :=
 dispatch (field 0 (.proj 0)) 0 [
   semBranchPR 0 1 [],semBranchPR 1 2 [semChildPR 2 true,semClosPR],
   semBranchPR 2 2 [semChildPR 2 false],semBranchPR 3 4 [semChildPR 4 false,semJoinPR],
   semBranchPR 4 0 [],semBranchPR 5 2 [semChildPR 1 false,semChildPR 2 true]]
def semPR := PRCourse.course semStepPR
def semM (w : M) := PRCourse.courseM semStepPR w
def semW (w : M) := semM w=O ∧ fieldM 0 w≤ₚ lit 3
def semEnv (w : M) := semM w=O ∧ (lit 4 : M)≤ₚ fieldM 0 w
def semChecks (a e : M) := exprOKM a ∧ width (majorM e)=P (widthM a)
def semJoinCheck (h i n x : M) := verifyM n (nodeM 5 [h,i])=S (majorM x)

theorem semChildE (i : Nat) (env : Bool) (w : M) :
    at2 (semChildPR i env) w (PRCourse.tableM semStepPR w)=O ↔
    fieldM i w<ₚ w ∧ (if env then semEnv (fieldM i w) else semW (fieldM i w)) := by
  unfold at2 semChildPR
  rw [guardOneE]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  rw [bitLeE,bitNonzero,bitEqE,bitNonzero]
  simp only [incE,fieldE',Equations.proj,push,Fin.cases_zero,numPRE]
  constructor
  · rintro ⟨hl,hprev,htag⟩
    change fieldM i w<ₚ w at hl
    have he := PRCourse.prevCorrectM semStepPR (field i (.proj 0)) w (show at2 (field i (.proj 0)) w (PRCourse.tableM semStepPR w)<ₚ w from by
      unfold at2;simpa only [fieldE',Equations.proj,push,Fin.cases_zero] using hl)
    change at2 (PRCourse.prev (field i (.proj 0))) w (PRCourse.tableM semStepPR w)=O at hprev
    rw [he] at hprev
    have hs : semM (fieldM i w)=O := by simpa only [semM,at2,fieldE',Equations.proj,push,Fin.cases_zero] using hprev
    refine ⟨hl,?_⟩
    cases env <;> simp only [Bool.false_eq_true,ite_false,ite_true] at htag ⊢
    · refine ⟨hs,?_⟩
      rw [bitLeE,bitNonzero,fieldE',fieldE',Equations.proj,push,Fin.cases_zero,numPRE] at htag
      exact htag
    · refine ⟨hs,?_⟩
      rw [bitLeE,bitNonzero,fieldE',fieldE',Equations.proj,push,Fin.cases_zero,numPRE] at htag
      exact htag
  · rintro ⟨hl,hh⟩
    have he := PRCourse.prevCorrectM semStepPR (field i (.proj 0)) w (show at2 (field i (.proj 0)) w (PRCourse.tableM semStepPR w)<ₚ w from by
      unfold at2;simpa only [fieldE',Equations.proj,push,Fin.cases_zero] using hl)
    refine ⟨hl,?_,?_⟩
    · change at2 (PRCourse.prev (field i (.proj 0))) w (PRCourse.tableM semStepPR w)=O
      rw [he]
      simp only [at2,fieldE',Equations.proj,push,Fin.cases_zero]
      cases env <;> exact hh.1
    · cases env <;> simp only [Bool.false_eq_true,ite_false,ite_true]
      · rw [bitLeE,bitNonzero,fieldE',fieldE',Equations.proj,push,Fin.cases_zero,numPRE]
        exact hh.2
      · rw [bitLeE,bitNonzero,fieldE',fieldE',Equations.proj,push,Fin.cases_zero,numPRE]
        exact hh.2

theorem semChildNE (i : Nat) (env : Bool) (w : M) :
    at2 (semChildPR i env) w (PRCourse.tableM semStepPR w)≠Z ↔
    fieldM i w<ₚ w ∧ (if env then semEnv (fieldM i w) else semW (fieldM i w)) := by
  rw [← semChildE]
  rcases guardBitM _ (push w (push (PRCourse.tableM semStepPR w) Fin.elim0)) with h|h
  · change at2 (semChildPR i env) w (PRCourse.tableM semStepPR w)=Z at h
    rw [h];exact iff_of_false (fun e => e rfl) (fun e => Equations.nz _ e.symm)
  · change at2 (semChildPR i env) w (PRCourse.tableM semStepPR w)=O at h
    rw [h];exact iff_of_true (Equations.nz _) rfl

theorem semClosNE (w tab : M) : at2 semClosPR w tab≠Z ↔ semChecks (fieldM 1 w) (fieldM 2 w) := by
  unfold at2 semClosPR semChecks
  have h : Aperture.PRA.eval (guardAll [one expressionPR (field 1 (.proj 0)),
      bitEq (one widthCode (one majorPR (field 2 (.proj 0)))) (one pred (one widthPR (field 1 (.proj 0))))] (numPR 1)) (push w (push tab Fin.elim0))≠Z ↔
    Aperture.PRA.eval (guardAll [one expressionPR (field 1 (.proj 0)),
      bitEq (one widthCode (one majorPR (field 2 (.proj 0)))) (one pred (one widthPR (field 1 (.proj 0))))] (numPR 1)) (push w (push tab Fin.elim0))=O := by
    rcases guardBitM _ (push w (push tab Fin.elim0)) with h|h
    · rw [h];exact iff_of_false (fun e => e rfl) (fun e => Equations.nz _ e.symm)
    · rw [h];exact iff_of_true (Equations.nz _) rfl
  rw [h,guardOneE]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  rw [bitEqE,bitNonzero]
  simp only [oneE,predE,fieldE',Equations.proj,push,Fin.cases_zero]
  rfl
theorem semJoinNE (w tab : M) : at2 semJoinPR w tab≠Z ↔ semJoinCheck (fieldM 1 w) (fieldM 2 w) (fieldM 3 w) (fieldM 4 w) := by
  unfold at2 semJoinPR semJoinCheck
  rw [bitEqE,bitNonzero]
  simp only [twoE,oneE,incE,mkPRE,List.map_cons,List.map_nil,fieldE',Equations.proj,push,Fin.cases_zero]
  rfl

theorem semSelectM (w : M) : semM w=selectM (fieldM 0 w) 0 [
  at2 (semBranchPR 0 1 []) w (PRCourse.tableM semStepPR w),
  at2 (semBranchPR 1 2 [semChildPR 2 true,semClosPR]) w (PRCourse.tableM semStepPR w),
  at2 (semBranchPR 2 2 [semChildPR 2 false]) w (PRCourse.tableM semStepPR w),
  at2 (semBranchPR 3 4 [semChildPR 4 false,semJoinPR]) w (PRCourse.tableM semStepPR w),
  at2 (semBranchPR 4 0 []) w (PRCourse.tableM semStepPR w),
  at2 (semBranchPR 5 2 [semChildPR 1 false,semChildPR 2 true]) w (PRCourse.tableM semStepPR w)] := by
  unfold semM
  rw [PRCourse.courseEqM]
  unfold at2 semStepPR
  simp only [dispatchAllE,List.map_cons,List.map_nil,fieldE',Equations.proj,push,Fin.cases_zero]

theorem semBranchE (tag len : Nat) (checks : List (PR 2)) (w : M) :
    at2 (semBranchPR tag len checks) w (PRCourse.tableM semStepPR w)=O ↔
    w=nodeM tag ((List.range len).map (fun i => fieldM (i+1) w)) ∧
      ∀ a∈checks, at2 a w (PRCourse.tableM semStepPR w)≠Z := by
  unfold at2 semBranchPR
  rw [guardOneE]
  simp only [List.mem_cons,forall_eq_or_imp]
  rw [checkSelfE,bitNonzero]
  simp only [Equations.proj,push,Fin.cases_zero]


inductive SemWitnessView : M → Prop where
 | num (n : M) : SemWitnessView (nodeM 0 [n])
 | clos (b e : M) : semEnv e → semChecks b e → SemWitnessView (nodeM 1 [b,e])
 | iter (n f : M) : semW f → SemWitnessView (nodeM 2 [n,f])
 | join (h i n x : M) : semW x → semJoinCheck h i n x → SemWitnessView (nodeM 3 [h,i,n,x])
inductive SemEnvView : M → Prop where
 | nil : SemEnvView (nodeM 4 [])
 | cons (w e : M) : semW w → semEnv e → SemEnvView (nodeM 5 [w,e])

theorem semWInv (w : M) (h : semW w) : SemWitnessView w := by
  obtain ⟨hs,ht⟩ := h
  rw [semSelectM] at hs
  simp only [selectM] at hs
  by_cases h0 : fieldM 0 w=lit 0
  · simp only [h0,ite_true] at hs
    obtain ⟨he,_⟩ := (semBranchE 0 1 [] w).mp hs
    change w=nodeM 0 [fieldM 1 w] at he
    exact he ▸ .num _
  · simp only [h0,ite_false] at hs
    by_cases h1 : fieldM 0 w=lit 1
    · simp only [h1,ite_true] at hs
      obtain ⟨he,hh⟩ := (semBranchE 1 2 _ w).mp hs
      change w=nodeM 1 [fieldM 1 w,fieldM 2 w] at he
      have hc := (semChildNE 2 true w).mp (hh _ (by simp))
      have hec := (semClosNE w _).mp (hh _ (by simp))
      exact he ▸ .clos _ _ hc.2 hec
    · simp only [h1,ite_false] at hs
      by_cases h2 : fieldM 0 w=lit 2
      · simp only [h2,ite_true] at hs
        obtain ⟨he,hh⟩ := (semBranchE 2 2 _ w).mp hs
        change w=nodeM 2 [fieldM 1 w,fieldM 2 w] at he
        have hc := (semChildNE 2 false w).mp (hh _ (by simp))
        exact he ▸ .iter _ _ hc.2
      · simp only [h2,ite_false] at hs
        by_cases h3 : fieldM 0 w=lit 3
        · simp only [h3,ite_true] at hs
          obtain ⟨he,hh⟩ := (semBranchE 3 4 _ w).mp hs
          change w=nodeM 3 [fieldM 1 w,fieldM 2 w,fieldM 3 w,fieldM 4 w] at he
          have hc := (semChildNE 4 false w).mp (hh _ (by simp))
          have hj := (semJoinNE w _).mp (hh _ (by simp))
          exact he ▸ .join _ _ _ _ hc.2 hj
        · simp only [h3,ite_false] at hs
          by_cases h4 : fieldM 0 w=lit 4
          · rw [h4,litLeIff'] at ht;omega
          · simp only [h4,ite_false] at hs
            by_cases h5 : fieldM 0 w=lit 5
            · rw [h5,litLeIff'] at ht;omega
            · simp only [h5,ite_false] at hs;exact False.elim (Equations.nz _ hs.symm)

theorem semEnvInv (w : M) (h : semEnv w) : SemEnvView w := by
  obtain ⟨hs,ht⟩ := h
  rw [semSelectM] at hs
  simp only [selectM] at hs
  have h0 : fieldM 0 w≠lit 0 := by intro e;rw [e,litLeIff'] at ht;omega
  have h1 : fieldM 0 w≠lit 1 := by intro e;rw [e,litLeIff'] at ht;omega
  have h2 : fieldM 0 w≠lit 2 := by intro e;rw [e,litLeIff'] at ht;omega
  have h3 : fieldM 0 w≠lit 3 := by intro e;rw [e,litLeIff'] at ht;omega
  simp only [h0,h1,h2,h3,ite_false] at hs
  by_cases h4 : fieldM 0 w=lit 4
  · simp only [h4,ite_true] at hs
    obtain ⟨he,_⟩ := (semBranchE 4 0 [] w).mp hs
    exact he ▸ .nil
  · simp only [h4,ite_false] at hs
    by_cases h5 : fieldM 0 w=lit 5
    · simp only [h5,ite_true] at hs
      obtain ⟨he,hh⟩ := (semBranchE 5 2 _ w).mp hs
      change w=nodeM 5 [fieldM 1 w,fieldM 2 w] at he
      have hc := (semChildNE 1 false w).mp (hh _ (by simp))
      have hd := (semChildNE 2 true w).mp (hh _ (by simp))
      exact he ▸ .cons _ _ hc.2 hd.2
    · simp only [h5,ite_false] at hs;exact False.elim (Equations.nz _ hs.symm)

theorem semNum (n : M)  : semW (nodeM 0 [n]) := by
  refine ⟨?_,?_⟩
  · rw [semSelectM]
    simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,eq_self,ite_true,ite_false]
    apply (semBranchE 0 1 [] _).mpr
    refine ⟨?_,?_⟩
    · change nodeM 0 [n]=nodeM 0 [fieldM 1 (nodeM 0 [n])]
      simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  · simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,litLeIff'];omega

theorem semClos (b e : M) (he : semEnv e) (hc : semChecks b e) : semW (nodeM 1 [b,e]) := by
  refine ⟨?_,?_⟩
  · rw [semSelectM]
    simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,show 1≠0 by decide,eq_self,ite_true,ite_false]
    apply (semBranchE 1 2 [semChildPR 2 true,semClosPR] _).mpr
    refine ⟨?_,?_⟩
    · change nodeM 1 [b,e]=nodeM 1 [fieldM 1 (nodeM 1 [b,e]),fieldM 2 (nodeM 1 [b,e])]
      simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl
      · apply (semChildNE 2 true _).mpr
        simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
        exact ⟨nodeFieldLt 1 [b,e] e (by simp),he⟩
      · exact (semClosNE _ _).mpr (by simpa only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] using hc)
  · simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,litLeIff'];omega

theorem semIter (n f : M) (hf : semW f) : semW (nodeM 2 [n,f]) := by
  refine ⟨?_,?_⟩
  · rw [semSelectM]
    simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,eq_self,ite_true,ite_false]
    apply (semBranchE 2 2 [semChildPR 2 false] _).mpr
    refine ⟨?_,?_⟩
    · change nodeM 2 [n,f]=nodeM 2 [fieldM 1 (nodeM 2 [n,f]),fieldM 2 (nodeM 2 [n,f])]
      simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      subst p
      apply (semChildNE 2 false _).mpr
      simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
      exact ⟨nodeFieldLt 2 [n,f] f (by simp),hf⟩
  · simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,litLeIff'];omega

theorem semJoin (h i n x : M) (hx : semW x) (hc : semJoinCheck h i n x) : semW (nodeM 3 [h,i,n,x]) := by
  refine ⟨?_,?_⟩
  · rw [semSelectM]
    simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,eq_self,ite_true,ite_false]
    apply (semBranchE 3 4 [semChildPR 4 false,semJoinPR] _).mpr
    refine ⟨?_,?_⟩
    · change nodeM 3 [h,i,n,x]=nodeM 3 [fieldM 1 (nodeM 3 [h,i,n,x]),fieldM 2 (nodeM 3 [h,i,n,x]),fieldM 3 (nodeM 3 [h,i,n,x]),fieldM 4 (nodeM 3 [h,i,n,x])]
      simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl
      · apply (semChildNE 4 false _).mpr
        simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
        exact ⟨nodeFieldLt 3 [h,i,n,x] x (by simp),hx⟩
      · exact (semJoinNE _ _).mpr (by simpa only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] using hc)
  · simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,litLeIff'];omega

theorem semNil   : semEnv (nodeM 4 [] : M) := by
  refine ⟨?_,?_⟩
  · rw [semSelectM]
    simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,show 4≠0 by decide,show 4≠1 by decide,show 4≠2 by decide,show 4≠3 by decide,eq_self,ite_true,ite_false]
    apply (semBranchE 4 0 [] _).mpr
    refine ⟨?_,?_⟩
    · change nodeM 4 []=nodeM 4 []
      simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  · simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,litLeIff'];omega

theorem semCons (x e : M) (hx : semW x) (he : semEnv e) : semEnv (nodeM 5 [x,e]) := by
  refine ⟨?_,?_⟩
  · rw [semSelectM]
    simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,litEqIff,show 5≠0 by decide,show 5≠1 by decide,show 5≠2 by decide,show 5≠3 by decide,show 5≠4 by decide,eq_self,ite_true,ite_false]
    apply (semBranchE 5 2 [semChildPR 1 false,semChildPR 2 true] _).mpr
    refine ⟨?_,?_⟩
    · change nodeM 5 [x,e]=nodeM 5 [fieldM 1 (nodeM 5 [x,e]),fieldM 2 (nodeM 5 [x,e])]
      simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl
      · apply (semChildNE 1 false _).mpr
        simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
        exact ⟨nodeFieldLt 5 [x,e] x (by simp),hx⟩
      · apply (semChildNE 2 true _).mpr
        simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
        exact ⟨nodeFieldLt 5 [x,e] e (by simp),he⟩
  · simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,litLeIff'];omega

#print axioms semWInv
#print axioms semEnvInv
#print axioms semClos
#print axioms semJoin
#print axioms semCons
#print axioms semChildE
#print axioms semClosNE
#print axioms semJoinNE
#print axioms semBranchE
end
end FiniteTrace.LazyNumeric

