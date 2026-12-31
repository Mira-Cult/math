import OrdinalAnalysisAdaptersBuchholzPRA436.GeneratorLegality

/-! Exact conventional legality recursion and generator legality in an
arbitrary PRA model. -/
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.PRAModel
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open FiniteTrace.PRCourse
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
omit [Ops M] [Model M] in
private theorem push0 {n : Nat} (x : M) (v : Fin n→M) : push x v 0=x := rfl
omit [Ops M] [Model M] in
private theorem push1 {n : Nat} (x y : M) (v : Fin n→M) : push x (push y v) 1=y := rfl

omit [Ops M] [Model M] in
private theorem push2 {n : Nat} (x y z : M) (v : Fin n→M) : push x (push y (push z v)) 2=z := rfl

theorem legalCourseM (n : M) : at1 legalPR n=courseM legalBody n := by
  unfold at1 legalPR
  rw [twoE,oneE,Equations.proj]
  rw [courseEqM]
  rfl

theorem legalZeroM : at1 legalPR (Z:M)=Aperture.PRA.O := by
  rw [legalCourseM,courseEqM]
  unfold at2 legalBody
  simp only [chooseE,Equations.proj,push0,condZ,incE,Equations.zero]
  rfl

private def argCode : PR 2 := one first (one second (one pred (.proj 0)))
private def tailCode : PR 2 := one second (one second (one pred (.proj 0)))
private theorem argCodeM (i a t w : M) : at2 argCode (node i a t) w=a := by
  unfold at2 argCode
  simp only [oneE,fE,gE,predE,Equations.proj,push0,node,predS,fstPair,sndPair]
private theorem tailCodeM (i a t w : M) : at2 tailCode (node i a t) w=t := by
  unfold at2 tailCode
  simp only [oneE,gE,predE,Equations.proj,push0,node,predS,sndPair]

theorem legalNodeM (i a t : M) :
    at1 legalPR (node i a t)=
      if at1 legalPR a=Z then Z else if at1 legalPR t=Z then Z else
        if at2 OPR i a=Z then Z else at3 headPR i a t := by
  rw [legalCourseM,courseEqM]
  unfold at2 legalBody
  simp only [chooseE,twoE,threeE,oneE,fE,gE,predE,Equations.proj,push0,node,condS,Equations.zero,predS,fstPair,sndPair]
  have ea : at2 (prev argCode) (node i a t) (tableM legalBody (node i a t))=at1 legalPR a := by
    rw [prevCorrectM]
    · rw [argCodeM,←legalCourseM]
    · rw [argCodeM]; exact nodeArgLT _ _ _
  have et : at2 (prev tailCode) (node i a t) (tableM legalBody (node i a t))=at1 legalPR t := by
    rw [prevCorrectM]
    · rw [tailCodeM,←legalCourseM]
    · rw [tailCodeM]; exact nodeTailLT _ _ _
  change cond (at2 (prev argCode) (node i a t) (tableM legalBody (node i a t))) Z
    (cond (at2 (prev tailCode) (node i a t) (tableM legalBody (node i a t))) Z
      (cond (at2 OPR i a) Z (at3 headPR i a t)))=_
  rw [ea,et]
  change _=(if at1 legalPR a=Z then Z else if at1 legalPR t=Z then Z else if at2 OPR i a=Z then Z else at3 headPR i a t)
  by_cases ha : at1 legalPR a=Z
  · rw [ha,condZ,ite_eq_left rfl]
  · rw [condNZ ha,ite_eq_right ha]
    by_cases ht : at1 legalPR t=Z
    · rw [ht,condZ,ite_eq_left rfl]
    · rw [condNZ ht,ite_eq_right ht]
      by_cases ho : at2 OPR i a=Z
      · rw [ho,condZ,ite_eq_left rfl]
      · rw [condNZ ho,ite_eq_right ho]


theorem headZeroM (i a : M) : at3 headPR i a Z=Aperture.PRA.O := by
  unfold at3 headPR
  simp only [chooseE,Equations.proj,push2,condZ,incE,Equations.zero]
  rfl

theorem headNodeM (i a j b u : M) :
    at3 headPR i a (node j b u)=
      if j<ₚ i then Aperture.PRA.O else if i=j then
        if a=b then Aperture.PRA.O else at2 comparePR b a else Z := by
  unfold at3 headPR
  simp only [chooseE,Equations.proj,push2,node,condS]
  by_cases h : j<ₚ i
  · rw [ite_eq_left h,ltIfYes]
    · rw [incE,Equations.zero]; rfl
    · simpa only [oneE,fE,predE,Equations.proj,push0,push2,predS,fstPair] using h
  · rw [ite_eq_right h,ltIfNo]
    · simp only [eqIfE',oneE,fE,gE,predE,Equations.proj,push0,push1,push2,predS,fstPair,sndPair,incE,Equations.zero,twoE]
      rfl
    · simp only [oneE,fE,predE,Equations.proj,push0,push2,predS,fstPair]
      exact (leOrLt i j).resolve_right h

theorem headBool (i a t : M) : at3 headPR i a t=Z ∨ at3 headPR i a t=Aperture.PRA.O := by
  rcases splitNode t with rfl|⟨j,b,u,rfl⟩
  · exact .inr (headZeroM _ _)
  rw [headNodeM]
  split
  · exact .inr rfl
  · split
    · split
      · exact .inr rfl
      · exact cmpBool b a
    · exact .inl rfl

theorem legalBool (t : M) : at1 legalPR t=Z ∨ at1 legalPR t=Aperture.PRA.O := by
  -- No induction is needed: every nonzero branch returns headPR directly.
  rcases splitNode t with rfl|⟨j,a,s,rfl⟩
  · exact .inr legalZeroM
  rw [legalNodeM]
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · split
      · exact .inl rfl
      · exact headBool j a s


private def firstLegalCheck : PR 2 :=
  let t : PR 2 := .proj 0
  let i := one first (.proj 1)
  let u := one second (.proj 1)
  let yes := inc (.zero : PR 2)
  chooseZero (one legalPR t) yes
    (chooseZero (three firstGeneratorPR t i u) yes
      (chooseZero (one legalPR u) .zero
        (chooseZero (two OPR i u) .zero yes)))

private theorem firstLegalExact (t i u : M) :
    at2 firstLegalCheck t (pairN i u)=Aperture.PRA.O ↔
      (at1 legalPR t≠Z → at3 firstGeneratorPR t i u≠Z →
       at1 legalPR u≠Z ∧ at2 OPR i u≠Z) := by
  unfold at2 firstLegalCheck
  simp only [chooseE,threeE,twoE,oneE,fE,gE,Equations.proj,push0,push1,fstPair,sndPair,incE,Equations.zero]
  by_cases ht : at1 legalPR t=Z
  · rw [ht,condZ]; exact iff_of_true rfl (fun h=>False.elim (h rfl))
  · rw [condNZ ht]
    by_cases hg : at3 firstGeneratorPR t i u=Z
    · rw [hg,condZ]; exact iff_of_true rfl (fun _ h=>False.elim (h rfl))
    · rw [condNZ hg]
      by_cases hu : at1 legalPR u=Z
      · rw [hu,condZ]
        exact iff_of_false (fun e=>Equations.nz _ e.symm) (fun h=>(h ht hg).1 rfl)
      · rw [condNZ hu]
        by_cases ho : at2 OPR i u=Z
        · rw [ho,condZ]
          exact iff_of_false (fun e=>Equations.nz _ e.symm) (fun h=>(h ht hg).2 ho)
        · rw [condNZ ho]
          exact iff_of_true rfl (fun _ _=>⟨hu,ho⟩)

theorem legalChildren (j a s : M) (h : at1 legalPR (node j a s)≠Z) :
    at1 legalPR a≠Z ∧ at1 legalPR s≠Z ∧ at2 OPR j a≠Z := by
  rw [legalNodeM] at h
  by_cases a0 : at1 legalPR a=Z
  · rw [ite_eq_left a0] at h; exact False.elim (h rfl)
  rw [ite_eq_right a0] at h
  by_cases s0 : at1 legalPR s=Z
  · rw [ite_eq_left s0] at h; exact False.elim (h rfl)
  rw [ite_eq_right s0] at h
  by_cases o0 : at2 OPR j a=Z
  · rw [ite_eq_left o0] at h; exact False.elim (h rfl)
  exact ⟨a0,s0,o0⟩

theorem firstGeneratorLegal (t i u : M) (h : at1 legalPR t≠Z)
    (g : at3 firstGeneratorPR t i u≠Z) :
    at1 legalPR u=Aperture.PRA.O ∧ at2 OPR i u=Aperture.PRA.O := by
  have h0 : at1 legalPR u≠Z ∧ at2 OPR i u≠Z := by
    apply (firstLegalExact t i u).mp _ h g
    apply strongBool firstLegalCheck (pairN i u)
    intro x ih
    apply (firstLegalExact x i u).mpr
    intro h g
    rcases splitNode x with rfl|⟨j,a,s,rfl⟩
    · exact False.elim (g (firstGeneratorZeroM _ _))
    have ⟨ha,hs,ho⟩ := legalChildren j a s h
    rw [firstGeneratorNodeM] at g
    by_cases hgs : at3 firstGeneratorPR s i u=Z
    · rw [ite_eq_left hgs] at g
      by_cases he : j=i
      · subst j
        rw [ite_eq_left rfl] at g
        by_cases eu : a=u
        · subst a; exact ⟨ha,ho⟩
        · rw [ite_eq_right eu] at g; exact False.elim (g rfl)
      · rw [ite_eq_right he] at g
        by_cases hl : i<ₚ j
        · rw [ite_eq_left hl] at g
          exact (firstLegalExact a i u).mp (ih a (nodeArgLT _ _ _)) ha g
        · rw [ite_eq_right hl] at g; exact False.elim (g rfl)
    · exact (firstLegalExact s i u).mp (ih s (nodeTailLT _ _ _)) hs hgs
  exact ⟨(legalBool u).resolve_left h0.1,(OPRBool i u).resolve_left h0.2⟩

#print axioms firstGeneratorLegal
#print axioms headBool
#print axioms legalBool
#print axioms legalNodeM
end ParameterFreeReaders.Buchholz.PRAModel
