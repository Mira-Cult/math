import FiniteOrderCollapsing.PRA.LazyPRAGeometryInvariant
set_option linter.unusedSimpArgs false
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M] {k : Nat}

def shapeChildPR (i : Nat) (env : Bool) : PR 2 :=
 let x : PR 2 := .proj 0
 let y := field i x
 guardAll [bitLe (inc y) x,bitEq (PRCourse.prev y) (numPR 1),
   if env then bitLe (numPR 4) (field 0 y) else bitLe (field 0 y) (numPR 3)] (numPR 1)
def shapeStepPR : PR 2 :=
 dispatch (field 0 (.proj 0)) 0 [
   numPR 1,shapeChildPR 2 true,shapeChildPR 2 false,shapeChildPR 4 false,numPR 1,
   guardAll [shapeChildPR 1 false,shapeChildPR 2 true] (numPR 1)]
def shapePR := PRCourse.course shapeStepPR
def shapeM (w : M) := PRCourse.courseM shapeStepPR w
def shapeW (w : M) := shapeM w=O ∧ fieldM 0 w≤ₚ lit 3
def shapeEnv (w : M) := shapeM w=O ∧ (lit 4 : M)≤ₚ fieldM 0 w

theorem shapeChildE (i : Nat) (env : Bool) (w : M) :
    at2 (shapeChildPR i env) w (PRCourse.tableM shapeStepPR w)=O ↔
    fieldM i w<ₚ w ∧ (if env then shapeEnv (fieldM i w) else shapeW (fieldM i w)) := by
  unfold at2 shapeChildPR
  rw [guardOneE]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  rw [bitLeE,bitNonzero,bitEqE,bitNonzero]
  simp only [incE,fieldE',Equations.proj,push,Fin.cases_zero,numPRE]
  constructor
  · rintro ⟨hl,hprev,htag⟩
    change fieldM i w<ₚ w at hl
    have he := PRCourse.prevCorrectM shapeStepPR (field i (.proj 0)) w (show at2 (field i (.proj 0)) w (PRCourse.tableM shapeStepPR w)<ₚ w from by
      unfold at2;simpa only [fieldE',Equations.proj,push,Fin.cases_zero] using hl)
    change at2 (PRCourse.prev (field i (.proj 0))) w (PRCourse.tableM shapeStepPR w)=O at hprev
    rw [he] at hprev
    have hs : shapeM (fieldM i w)=O := by simpa only [shapeM,at2,fieldE',Equations.proj,push,Fin.cases_zero] using hprev
    refine ⟨hl,?_⟩
    cases env <;> simp only [Bool.false_eq_true,ite_false,ite_true] at htag ⊢
    · refine ⟨hs,?_⟩
      rw [bitLeE,bitNonzero,fieldE',fieldE',Equations.proj,push,Fin.cases_zero,numPRE] at htag
      exact htag
    · refine ⟨hs,?_⟩
      rw [bitLeE,bitNonzero,fieldE',fieldE',Equations.proj,push,Fin.cases_zero,numPRE] at htag
      exact htag
  · rintro ⟨hl,hh⟩
    have he := PRCourse.prevCorrectM shapeStepPR (field i (.proj 0)) w (show at2 (field i (.proj 0)) w (PRCourse.tableM shapeStepPR w)<ₚ w from by
      unfold at2;simpa only [fieldE',Equations.proj,push,Fin.cases_zero] using hl)
    refine ⟨hl,?_,?_⟩
    · change at2 (PRCourse.prev (field i (.proj 0))) w (PRCourse.tableM shapeStepPR w)=O
      rw [he]
      simp only [at2,fieldE',Equations.proj,push,Fin.cases_zero]
      cases env <;> exact hh.1
    · cases env <;> simp only [Bool.false_eq_true,ite_false,ite_true]
      · rw [bitLeE,bitNonzero,fieldE',fieldE',Equations.proj,push,Fin.cases_zero,numPRE]
        exact hh.2
      · rw [bitLeE,bitNonzero,fieldE',fieldE',Equations.proj,push,Fin.cases_zero,numPRE]
        exact hh.2

theorem shapeSelectM (w : M) : shapeM w=selectM (fieldM 0 w) 0 [
  O,at2 (shapeChildPR 2 true) w (PRCourse.tableM shapeStepPR w),
  at2 (shapeChildPR 2 false) w (PRCourse.tableM shapeStepPR w),
  at2 (shapeChildPR 4 false) w (PRCourse.tableM shapeStepPR w),O,
  at2 (guardAll [shapeChildPR 1 false,shapeChildPR 2 true] (numPR 1)) w (PRCourse.tableM shapeStepPR w)] := by
  unfold shapeM
  rw [PRCourse.courseEqM]
  unfold shapeStepPR at2
  simp only [dispatchAllE,List.map_cons,List.map_nil,fieldE',Equations.proj,push,Fin.cases_zero,numPRE,O,lit]


theorem litLeIff' (a b : Nat) : ((lit a : M)≤ₚ lit b) ↔ a≤b := by
  induction a generalizing b with
  | zero => exact iff_of_true (leZ _) (Nat.zero_le _)
  | succ a ih =>
    cases b with
    | zero =>
      constructor
      · exact fun h => False.elim (noSuccZ _ h)
      · omega
    | succ b =>
      constructor
      · intro h;exact Nat.succ_le_succ ((ih b).mp (lePred h))
      · intro h;exact leSucc ((ih b).mpr (Nat.le_of_succ_le_succ h))

theorem guardBitM (checks : List (PR k)) (xs : Fin k → M) :
    Aperture.PRA.eval (guardAll checks (numPR 1)) xs=Z ∨ Aperture.PRA.eval (guardAll checks (numPR 1)) xs=O := by
  induction checks with
  | nil => right; exact numPRE _ _
  | cons a l ih =>
    unfold guardAll
    rw [List.foldr_cons,chooseE,Equations.zero]
    change cond (Aperture.PRA.eval a xs) Z (Aperture.PRA.eval (guardAll l (numPR 1)) xs)=Z ∨ cond (Aperture.PRA.eval a xs) Z (Aperture.PRA.eval (guardAll l (numPR 1)) xs)=O
    by_cases h : Aperture.PRA.eval a xs=Z
    · rw [h,condZ];exact Or.inl rfl
    · rw [condNZ h];exact ih

theorem shapeChildBit (i : Nat) (env : Bool) (w tab : M) :
    at2 (shapeChildPR i env) w tab=Z ∨ at2 (shapeChildPR i env) w tab=O := by
  exact guardBitM _ _

theorem shapeChildrenE (w : M) :
    at2 (guardAll [shapeChildPR 1 false,shapeChildPR 2 true] (numPR 1)) w (PRCourse.tableM shapeStepPR w)=O ↔
    (fieldM 1 w<ₚ w ∧ shapeW (fieldM 1 w)) ∧ (fieldM 2 w<ₚ w ∧ shapeEnv (fieldM 2 w)) := by
  unfold at2
  rw [guardOneE]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  constructor
  · rintro ⟨h1,h2⟩
    have q1 := shapeChildBit 1 false w (PRCourse.tableM shapeStepPR w)
    have q2 := shapeChildBit 2 true w (PRCourse.tableM shapeStepPR w)
    exact ⟨(shapeChildE 1 false w).mp (q1.resolve_left h1),(shapeChildE 2 true w).mp (q2.resolve_left h2)⟩
  · rintro ⟨h1,h2⟩
    have q1 := (shapeChildE 1 false w).mpr h1
    have q2 := (shapeChildE 2 true w).mpr h2
    exact ⟨by intro e;exact Equations.nz _ (q1.symm.trans e),by intro e;exact Equations.nz _ (q2.symm.trans e)⟩

theorem shapeWTag (w : M) (hw : shapeW w) :
    fieldM 0 w=lit 0 ∨ fieldM 0 w=lit 1 ∨ fieldM 0 w=lit 2 ∨ fieldM 0 w=lit 3 := by
  obtain ⟨h,ht⟩ := hw
  rw [shapeSelectM] at h
  simp only [selectM] at h
  by_cases h0 : fieldM 0 w=lit 0
  · exact Or.inl h0
  · simp only [h0,ite_false] at h
    by_cases h1 : fieldM 0 w=lit 1
    · exact Or.inr (Or.inl h1)
    · simp only [h1,ite_false] at h
      by_cases h2 : fieldM 0 w=lit 2
      · exact Or.inr (Or.inr (Or.inl h2))
      · simp only [h2,ite_false] at h
        by_cases h3 : fieldM 0 w=lit 3
        · exact Or.inr (Or.inr (Or.inr h3))
        · simp only [h3,ite_false] at h
          by_cases h4 : fieldM 0 w=lit 4
          · rw [h4,litLeIff'] at ht;omega
          · simp only [h4,ite_false] at h
            by_cases h5 : fieldM 0 w=lit 5
            · rw [h5,litLeIff'] at ht;omega
            · simp only [h5,ite_false] at h
              exact False.elim (Equations.nz _ h.symm)

theorem shapeEnvTag (w : M) (hw : shapeEnv w) : fieldM 0 w=lit 4 ∨ fieldM 0 w=lit 5 := by
  obtain ⟨h,ht⟩ := hw
  rw [shapeSelectM] at h
  simp only [selectM] at h
  have h0 : fieldM 0 w≠lit 0 := by intro e;rw [e,litLeIff'] at ht;omega
  have h1 : fieldM 0 w≠lit 1 := by intro e;rw [e,litLeIff'] at ht;omega
  have h2 : fieldM 0 w≠lit 2 := by intro e;rw [e,litLeIff'] at ht;omega
  have h3 : fieldM 0 w≠lit 3 := by intro e;rw [e,litLeIff'] at ht;omega
  simp only [h0,h1,h2,h3,ite_false] at h
  by_cases h4 : fieldM 0 w=lit 4
  · exact Or.inl h4
  · simp only [h4,ite_false] at h
    by_cases h5 : fieldM 0 w=lit 5
    · exact Or.inr h5
    · simp only [h5,ite_false] at h;exact False.elim (Equations.nz _ h.symm)


theorem shapeNum (w : M) (ht : fieldM 0 w=lit 0) : shapeW w := by
  refine ⟨?_,?_⟩
  · rw [shapeSelectM,ht];simp only [selectM,eq_self,ite_true]
  · rw [ht,litLeIff'];omega

theorem shapeNil (e : M) (ht : fieldM 0 e=lit 4) : shapeEnv e := by
  refine ⟨?_,?_⟩
  · rw [shapeSelectM,ht];simp only [selectM,litEqIff,show 4≠0 by decide,show 4≠1 by decide,show 4≠2 by decide,show 4≠3 by decide,eq_self,ite_true,ite_false]
  · rw [ht,litLeIff'];omega

theorem shapeWClosInv (w : M) (h : shapeW w) (ht : fieldM 0 w=lit 1) : shapeEnv (fieldM 2 w) := by
  have hh := h.1
  rw [shapeSelectM,ht] at hh
  simp only [selectM,litEqIff,Nat.one_ne_zero,eq_self,ite_true,ite_false] at hh
  exact ((shapeChildE 2 true w).mp hh).2

theorem shapeWIterInv (w : M) (h : shapeW w) (ht : fieldM 0 w=lit 2) : shapeW (fieldM 2 w) := by
  have hh := h.1
  rw [shapeSelectM,ht] at hh
  simp only [selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,eq_self,ite_true,ite_false] at hh
  exact ((shapeChildE 2 false w).mp hh).2

theorem shapeWJoinInv (w : M) (h : shapeW w) (ht : fieldM 0 w=lit 3) : fieldM 4 w<ₚ w ∧ shapeW (fieldM 4 w) := by
  have hh := h.1
  rw [shapeSelectM,ht] at hh
  simp only [selectM,litEqIff,show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,eq_self,ite_true,ite_false] at hh
  exact (shapeChildE 4 false w).mp hh

theorem shapeEConsInv (w : M) (h : shapeEnv w) (ht : fieldM 0 w=lit 5) : shapeW (fieldM 1 w) ∧ shapeEnv (fieldM 2 w) := by
  have hh := h.1
  rw [shapeSelectM,ht] at hh
  simp only [selectM,litEqIff,show 5≠0 by decide,show 5≠1 by decide,show 5≠2 by decide,show 5≠3 by decide,show 5≠4 by decide,eq_self,ite_true,ite_false] at hh
  have hp := (shapeChildrenE w).mp hh
  exact ⟨hp.1.2,hp.2.2⟩

theorem shapeClos (x e : M) (h : shapeEnv e) : shapeW (nodeM 1 [x,e]) := by
  let w := nodeM 1 [x,e]
  have ht : fieldM 0 w=lit 1 := by simp [w,fieldNodeListM]
  refine ⟨?_,?_⟩
  · rw [shapeSelectM,ht];simp only [selectM,litEqIff,Nat.one_ne_zero,eq_self,ite_true,ite_false]
    apply (shapeChildE 2 true w).mpr
    simp only [w,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    exact ⟨nodeFieldLt 1 [x,e] e (by simp),h⟩
  · rw [ht,litLeIff'];omega

theorem shapeIter (x f : M) (h : shapeW f) : shapeW (nodeM 2 [x,f]) := by
  let w := nodeM 2 [x,f]
  have ht : fieldM 0 w=lit 2 := by simp [w,fieldNodeListM]
  refine ⟨?_,?_⟩
  · rw [shapeSelectM,ht];simp only [selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,eq_self,ite_true,ite_false]
    apply (shapeChildE 2 false w).mpr
    simp only [w,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    exact ⟨nodeFieldLt 2 [x,f] f (by simp),h⟩
  · rw [ht,litLeIff'];omega

theorem shapeJoin (x y z f : M) (h : shapeW f) : shapeW (nodeM 3 [x,y,z,f]) := by
  let w := nodeM 3 [x,y,z,f]
  have ht : fieldM 0 w=lit 3 := by simp [w,fieldNodeListM]
  refine ⟨?_,?_⟩
  · rw [shapeSelectM,ht];simp only [selectM,litEqIff,show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,eq_self,ite_true,ite_false]
    apply (shapeChildE 4 false w).mpr
    simp only [w,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    exact ⟨nodeFieldLt 3 [x,y,z,f] f (by simp),h⟩
  · rw [ht,litLeIff'];omega

theorem shapeCons (x e : M) (hx : shapeW x) (he : shapeEnv e) : shapeEnv (nodeM 5 [x,e]) := by
  let w := nodeM 5 [x,e]
  have ht : fieldM 0 w=lit 5 := by simp [w,fieldNodeListM]
  refine ⟨?_,?_⟩
  · rw [shapeSelectM,ht];simp only [selectM,litEqIff,show 5≠0 by decide,show 5≠1 by decide,show 5≠2 by decide,show 5≠3 by decide,show 5≠4 by decide,eq_self,ite_true,ite_false]
    apply (shapeChildrenE w).mpr
    simp only [w,fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    exact ⟨⟨nodeFieldLt 5 [x,e] x (by simp),hx⟩,⟨nodeFieldLt 5 [x,e] e (by simp),he⟩⟩
  · rw [ht,litLeIff'];omega

#print axioms shapeJoin
#print axioms shapeCons
#print axioms shapeWJoinInv
#print axioms shapeEConsInv
#print axioms shapeChildE
#print axioms shapeWTag
#print axioms shapeEnvTag
#print axioms shapeSelectM
end
end FiniteTrace.LazyNumeric

