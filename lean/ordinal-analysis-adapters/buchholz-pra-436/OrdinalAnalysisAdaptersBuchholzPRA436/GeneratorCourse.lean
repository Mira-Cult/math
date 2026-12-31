import OrdinalAnalysisAdaptersBuchholzPRA436.ComparatorRecursion
import ParameterFreeReadersCoding.BuchholzGenerators

/-! Model equations for the actual two-parameter course table of
Buchholz generator predicates. -/
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.PRAModel
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]
omit [Ops M] [Model M] in
private theorem push0 {n : Nat} (x : M) (v : Fin n→M) : push x v 0=x := rfl
omit [Ops M] [Model M] in
private theorem push1 {n : Nat} (x y : M) (v : Fin n→M) : push x (push y v) 1=y := rfl
omit [Ops M] [Model M] in
private theorem push2 {n : Nat} (x y z : M) (v : Fin n→M) : push x (push y (push z v)) 2=z := rfl
omit [Ops M] [Model M] in
private theorem push3 {n : Nat} (x y z w : M) (v : Fin n→M) : push x (push y (push z (push w v))) 3=w := rfl

def at4M (f : PR 4) (a b c d : M) :=
  eval f (push a (push b (push c (push d Fin.elim0))))

theorem fourE {n : Nat} (f : PR 4) (a b c d : PR n) (v : Fin n→M) :
    eval (four f a b c d) v=at4M f (eval a v) (eval b v) (eval c v) (eval d v) := by
  unfold four at4M
  rw [Equations.comp]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl
    (fun l => Fin.cases rfl (fun z => Fin.elim0 z) l) k) j) i

theorem threeE {n : Nat} (f : PR 3) (a b c : PR n) (v : Fin n→M) :
    eval (three f a b c) v=at3 f (eval a v) (eval b v) (eval c v) := by
  unfold three at3
  rw [Equations.comp]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun l => Fin.elim0 l) k) j) i

def table2M (f : PR 4) (n i u : M) := at3 (table2PR f) n i u

theorem table2ZeroM (f : PR 4) (i u : M) : table2M f Z i u=Z := by
  unfold table2M at3 table2PR
  rw [Equations.recZ,Equations.zero]

theorem table2SuccM (f : PR 4) (n i u : M) :
    table2M f (S n) i u=consN (at4M f n (table2M f n i u) i u) (table2M f n i u) := by
  unfold table2M at3 table2PR table2Body
  rw [Equations.recS,incE,pairE,fourE]
  simp only [Equations.proj,push0,push1,push2,push3]
  rfl

theorem table2DropM (f : PR 4) (n i u k : M) (h : k≤ₚ n) :
    drop k (table2M f n i u)=table2M f (n⊖ₚ k) i u := by
  revert h
  refine Model.induction (fun k => k≤ₚ n → drop k (table2M f n i u)=table2M f (n⊖ₚ k) i u)
    (by unfold table2M; pra_matrix) ?_ ?_ k
  · intro _
    rw [dropZ,subZ]
  · intro j ih h
    rw [dropS,ih (leTrans (leStep _) h),ltDiff h,table2SuccM,tailCons]

theorem table2SlotM (f : PR 4) (n i u k : M) (h : k<ₚ n) :
    slot k (table2M f n i u)=at4M f (n⊖ₚ S k) (table2M f (n⊖ₚ S k) i u) i u := by
  unfold slot
  rw [table2DropM f n i u k (leTrans (leStep _) h),ltDiff h,table2SuccM,headCons]

theorem table2LookupM (f : PR 4) (n i u k : M) (h : k<ₚ n) :
    slot (P n⊖ₚ k) (table2M f n i u)=at4M f k (table2M f k i u) i u := by
  have hn : n≠Z := fun e => noSuccZ _ (e ▸ h)
  have e : P n⊖ₚ k=n⊖ₚ S k := by rw [←pos hn,subSS,predS]
  rw [e,table2SlotM f n i u _ (reflectLt h),reflectTwice h]


theorem generatorCourseM (n i u : M) :
    at3 generatorPR n i u=at4M generatorBody n (table2M generatorBody n i u) i u := by
  unfold at3 generatorPR
  rw [fourE,threeE]
  simp only [Equations.proj,push0,push1,push2]
  rfl

theorem firstGeneratorCourseM (n i u : M) :
    at3 firstGeneratorPR n i u=at4M firstGeneratorBody n (table2M firstGeneratorBody n i u) i u := by
  unfold at3 firstGeneratorPR
  rw [fourE,threeE]
  simp only [Equations.proj,push0,push1,push2]
  rfl

theorem generatorZeroM (i u : M) : at3 generatorPR Z i u=Z := by
  rw [generatorCourseM]
  unfold at4M generatorBody
  simp only [chooseE,Equations.proj,push0,condZ,Equations.zero]

theorem firstGeneratorZeroM (i u : M) : at3 firstGeneratorPR Z i u=Z := by
  rw [firstGeneratorCourseM]
  unfold at4M firstGeneratorBody
  simp only [chooseE,Equations.proj,push0,condZ,Equations.zero]

attribute [local instance] Classical.propDecidable

private theorem condEq (a b c : M) : cond a b c=(if a=Z then b else c) := by
  split
  · rename_i h; rw [h,condZ]
  · rename_i h; exact condNZ h _ _

theorem generatorNodeM (j a t i u : M) :
    at3 generatorPR (node j a t) i u=
      if at3 generatorPR t i u=Z then
        if j<ₚ i then Z else if a=u then Aperture.PRA.O else at3 generatorPR a i u
      else Aperture.PRA.O := by
  rw [generatorCourseM]
  unfold at4M generatorBody tableLookup
  simp only [chooseE,headE,twoE,oneE,subE,predE,gE,Equations.proj,
    push0,push1,incE,Equations.zero,node,predS,sndPair,condS,iterE]
  change cond (slot (pairN j (pairN a t)⊖ₚ t) (table2M generatorBody (node j a t) i u))
    _ Aperture.PRA.O=_
  have ht := table2LookupM generatorBody (node j a t) i u t (nodeTailLT j a t)
  rw [← generatorCourseM] at ht
  simp only [node,predS] at ht
  change slot (pairN j (pairN a t)⊖ₚ t) (table2M generatorBody (node j a t) i u)=_ at ht
  rw [ht,condEq]
  by_cases h : j<ₚ i
  · rw [ite_eq_left h]
    congr 1
    rw [ltIfYes]
    · exact Equations.zero _
    · simpa only [oneE,fE,predE,Equations.proj,push0,push2,predS,fstPair] using h
  · rw [ite_eq_right h]
    congr 1
    rw [ltIfNo]
    · simp only [eqIfE',oneE,fE,gE,predE,Equations.proj,push0,push3,predS,fstPair,sndPair,
        incE,Equations.zero,headE,twoE,subE,iterE]
      change (if a=u then Aperture.PRA.O else slot (pairN j (pairN a t)⊖ₚ a) (table2M generatorBody (node j a t) i u))=_
      have ha := table2LookupM generatorBody (node j a t) i u a (nodeArgLT j a t)
      rw [← generatorCourseM] at ha
      simp only [node,predS] at ha
      change slot (pairN j (pairN a t)⊖ₚ a) (table2M generatorBody (node j a t) i u)=_ at ha
      rw [ha]
    · simp only [oneE,fE,predE,Equations.proj,push0,push2,predS,fstPair]
      exact (leOrLt i j).resolve_right h


theorem firstGeneratorNodeM (j a t i u : M) :
    at3 firstGeneratorPR (node j a t) i u=
      if at3 firstGeneratorPR t i u=Z then
        if j=i then (if a=u then Aperture.PRA.O else Z)
        else if i<ₚ j then at3 firstGeneratorPR a i u else Z
      else Aperture.PRA.O := by
  rw [firstGeneratorCourseM]
  unfold at4M firstGeneratorBody tableLookup
  simp only [chooseE,headE,twoE,oneE,subE,predE,gE,Equations.proj,
    push0,push1,incE,Equations.zero,node,predS,sndPair,condS,iterE]
  change cond (slot (pairN j (pairN a t)⊖ₚ t) (table2M firstGeneratorBody (node j a t) i u))
    _ Aperture.PRA.O=_
  have ht := table2LookupM firstGeneratorBody (node j a t) i u t (nodeTailLT j a t)
  rw [← firstGeneratorCourseM] at ht
  simp only [node,predS] at ht
  change slot (pairN j (pairN a t)⊖ₚ t) (table2M firstGeneratorBody (node j a t) i u)=_ at ht
  rw [ht,condEq]
  congr 1
  rw [eqIfE']
  simp only [oneE,fE,predE,Equations.proj,push0,push2,predS,fstPair]
  by_cases h : j=i
  · rw [ite_eq_left h,ite_eq_left h]
    simp only [eqIfE',oneE,fE,gE,predE,Equations.proj,push0,push3,predS,fstPair,sndPair,incE,Equations.zero]
    rfl
  · rw [ite_eq_right h,ite_eq_right h]
    by_cases l : i<ₚ j
    · rw [ite_eq_left l,ltIfYes]
      · simp only [headE,twoE,subE,oneE,predE,fE,gE,Equations.proj,push0,push1,predS,fstPair,sndPair,iterE]
        change slot (pairN j (pairN a t)⊖ₚ a) (table2M firstGeneratorBody (node j a t) i u)=_
        have ha := table2LookupM firstGeneratorBody (node j a t) i u a (nodeArgLT j a t)
        rw [← firstGeneratorCourseM] at ha
        simp only [node,predS] at ha
        change slot (pairN j (pairN a t)⊖ₚ a) (table2M firstGeneratorBody (node j a t) i u)=_ at ha
        exact ha
      · simpa only [oneE,fE,predE,Equations.proj,push0,push2,predS,fstPair] using l
    · rw [ite_eq_right l,ltIfNo]
      · exact Equations.zero _
      · simp only [oneE,fE,predE,Equations.proj,push0,push2,predS,fstPair]
        exact (leOrLt j i).resolve_right l


private def genBoundCheck : PR 2 :=
  let n : PR 2 := .proj 0
  let i := one first (.proj 1)
  let u := one second (.proj 1)
  chooseZero (three generatorPR n i u) (inc .zero)
    (ltIf u n (inc .zero) .zero)

private theorem genBoundExact (n i u : M) :
    at2 genBoundCheck n (pairN i u)=Aperture.PRA.O ↔
      (at3 generatorPR n i u≠Z → u<ₚ n) := by
  unfold at2 genBoundCheck
  rw [chooseE,threeE]
  simp only [Equations.proj,push0,push1,oneE,fE,gE,fstPair,sndPair,incE,Equations.zero]
  by_cases h : at3 generatorPR n i u=Z
  · rw [h,condZ]
    exact iff_of_true rfl (fun hn=>False.elim (hn rfl))
  · rw [condNZ h]
    by_cases l : u<ₚ n
    · rw [ltIfYes]
      · simp only [incE,Equations.zero]
        exact iff_of_true rfl (fun _=>l)
      · simpa only [oneE,gE,Equations.proj,push0,push1,sndPair] using l
    · rw [ltIfNo]
      · rw [Equations.zero]
        exact iff_of_false (fun he=>Equations.nz _ he.symm) (fun k=>l (k h))
      · simp only [oneE,gE,Equations.proj,push0,push1,sndPair]
        exact (leOrLt n u).resolve_right l

theorem generatorBound (n i u : M) (h : at3 generatorPR n i u≠Z) : u<ₚ n := by
  apply (genBoundExact n i u).mp _ h
  apply strongBool genBoundCheck (pairN i u)
  intro x ih
  apply (genBoundExact x i u).mpr
  intro h
  rcases splitNode x with rfl|⟨j,a,t,rfl⟩
  · exact False.elim (h (generatorZeroM i u))
  rw [generatorNodeM] at h
  by_cases ht : at3 generatorPR t i u=Z
  · rw [ite_eq_left ht] at h
    by_cases hi : j<ₚ i
    · rw [ite_eq_left hi] at h
      exact False.elim (h rfl)
    rw [ite_eq_right hi] at h
    by_cases he : a=u
    · subst u; exact nodeArgLT _ _ _
    rw [ite_eq_right he] at h
    exact leTrans (((genBoundExact a i u).mp (ih a (nodeArgLT _ _ _))) h) (leTrans (leStep _) (nodeArgLT _ _ _))
  · exact leTrans (((genBoundExact t i u).mp (ih t (nodeTailLT _ _ _))) ht) (leTrans (leStep _) (nodeTailLT _ _ _))

private def genIncludeCheck : PR 2 :=
  let n : PR 2 := .proj 0
  let i := one first (.proj 1)
  let u := one second (.proj 1)
  chooseZero (three firstGeneratorPR n i u) (inc .zero)
    (chooseZero (three generatorPR n i u) .zero (inc .zero))

private theorem genIncludeExact (n i u : M) :
    at2 genIncludeCheck n (pairN i u)=Aperture.PRA.O ↔
      (at3 firstGeneratorPR n i u≠Z → at3 generatorPR n i u≠Z) := by
  unfold at2 genIncludeCheck
  simp only [chooseE,threeE,oneE,fE,gE,Equations.proj,push0,push1,fstPair,sndPair,incE,Equations.zero]
  by_cases hf : at3 firstGeneratorPR n i u=Z
  · rw [hf,condZ]
    exact iff_of_true rfl (fun h=>False.elim (h rfl))
  · rw [condNZ hf]
    by_cases hg : at3 generatorPR n i u=Z
    · rw [hg,condZ]
      exact iff_of_false (fun h=>Equations.nz _ h.symm) (fun h=>h hf rfl)
    · rw [condNZ hg]
      exact iff_of_true rfl (fun _=>hg)

theorem generatorIncludesFirst (n i u : M) (h : at3 firstGeneratorPR n i u≠Z) :
    at3 generatorPR n i u≠Z := by
  apply (genIncludeExact n i u).mp _ h
  apply strongBool genIncludeCheck (pairN i u)
  intro x ih
  apply (genIncludeExact x i u).mpr
  intro h
  rcases splitNode x with rfl|⟨j,a,t,rfl⟩
  · exact False.elim (h (firstGeneratorZeroM i u))
  rw [firstGeneratorNodeM] at h
  rw [generatorNodeM]
  by_cases hft : at3 firstGeneratorPR t i u=Z
  · rw [ite_eq_left hft] at h
    by_cases hgt : at3 generatorPR t i u=Z
    · rw [ite_eq_left hgt]
      by_cases he : j=i
      · subst j
        rw [ite_eq_left rfl] at h
        rw [ite_eq_right (notLT i)]
        by_cases ae : a=u
        · rw [ite_eq_left ae]; exact Equations.nz _
        · rw [ite_eq_right ae] at h; exact False.elim (h rfl)
      · rw [ite_eq_right he] at h
        by_cases hl : i<ₚ j
        · rw [ite_eq_left hl] at h
          have hn : ¬j<ₚ i := fun k=>notLT i (leTrans hl (leTrans (leStep _) k))
          rw [ite_eq_right hn]
          by_cases ae : a=u
          · rw [ite_eq_left ae]; exact Equations.nz _
          · rw [ite_eq_right ae]
            exact (genIncludeExact a i u).mp (ih a (nodeArgLT _ _ _)) h
        · rw [ite_eq_right hl] at h
          exact False.elim (h rfl)
    · rw [ite_eq_right hgt]; exact Equations.nz _
  · have ht := (genIncludeExact t i u).mp (ih t (nodeTailLT _ _ _)) hft
    rw [ite_eq_right ht]
    exact Equations.nz _


private def boolCheck3 (f : PR 3) : PR 2 :=
  let n : PR 2 := .proj 0
  let i := one first (.proj 1)
  let u := one second (.proj 1)
  let v := three f n i u
  let yes := inc (.zero : PR 2)
  chooseZero v yes (eqIf v yes yes .zero)

private theorem boolCheck3Exact (f : PR 3) (n i u : M) :
    at2 (boolCheck3 f) n (pairN i u)=Aperture.PRA.O ↔
      at3 f n i u=Z ∨ at3 f n i u=Aperture.PRA.O := by
  unfold at2 boolCheck3
  simp only [chooseE,threeE,oneE,fE,gE,Equations.proj,push0,push1,fstPair,sndPair,incE,Equations.zero]
  rw [condEq]
  by_cases hz : at3 f n i u=Z
  · rw [ite_eq_left hz]
    exact iff_of_true rfl (.inl hz)
  · rw [ite_eq_right hz,eqIfE']
    simp only [threeE,oneE,fE,gE,Equations.proj,push0,push1,fstPair,sndPair,incE,Equations.zero]
    change (if at3 f n i u=Aperture.PRA.O then Aperture.PRA.O else Z)=Aperture.PRA.O ↔ _
    by_cases ho : at3 f n i u=Aperture.PRA.O
    · rw [ite_eq_left ho]
      exact iff_of_true rfl (.inr ho)
    · rw [ite_eq_right ho]
      exact iff_of_false (fun he=>Equations.nz _ he.symm) (fun h=>h.elim hz ho)

theorem generatorBool (n i u : M) :
    at3 generatorPR n i u=Z ∨ at3 generatorPR n i u=Aperture.PRA.O := by
  apply (boolCheck3Exact generatorPR n i u).mp
  apply strongBool (boolCheck3 generatorPR) (pairN i u)
  intro x ih
  apply (boolCheck3Exact generatorPR x i u).mpr
  rcases splitNode x with rfl|⟨j,a,t,rfl⟩
  · exact .inl (generatorZeroM _ _)
  rw [generatorNodeM]
  split
  · split
    · exact .inl rfl
    · split
      · exact .inr rfl
      · exact (boolCheck3Exact generatorPR a i u).mp (ih a (nodeArgLT _ _ _))
  · exact .inr rfl

theorem firstGeneratorBool (n i u : M) :
    at3 firstGeneratorPR n i u=Z ∨ at3 firstGeneratorPR n i u=Aperture.PRA.O := by
  apply (boolCheck3Exact firstGeneratorPR n i u).mp
  apply strongBool (boolCheck3 firstGeneratorPR) (pairN i u)
  intro x ih
  apply (boolCheck3Exact firstGeneratorPR x i u).mpr
  rcases splitNode x with rfl|⟨j,a,t,rfl⟩
  · exact .inl (firstGeneratorZeroM _ _)
  rw [firstGeneratorNodeM]
  split
  · split
    · split
      · exact .inr rfl
      · exact .inl rfl
    · split
      · exact (boolCheck3Exact firstGeneratorPR a i u).mp (ih a (nodeArgLT _ _ _))
      · exact .inl rfl
  · exact .inr rfl

#print axioms generatorBool
#print axioms firstGeneratorBool
#print axioms generatorBound
#print axioms generatorIncludesFirst
#print axioms firstGeneratorNodeM
#print axioms generatorNodeM
#print axioms table2LookupM
end ParameterFreeReaders.Buchholz.PRAModel
