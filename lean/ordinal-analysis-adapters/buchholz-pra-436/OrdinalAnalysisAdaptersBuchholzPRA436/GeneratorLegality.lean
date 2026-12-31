import OrdinalAnalysisAdaptersBuchholzPRA436.GeneratorCourse
import OrdinalAnalysisAdaptersBuchholzPRA436.ComparatorOrder
import ParameterFreeReadersCoding.BuchholzLegality

/-! Actual generator guard and threshold facts for arbitrary PRA models. -/
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.PRAModel
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]

omit [Ops M] [Model M] in
private theorem push0 {n : Nat} (x : M) (v : Fin n→M) : push x v 0=x := rfl
omit [Ops M] [Model M] in
private theorem push1 {n : Nat} (x y : M) (v : Fin n→M) : push x (push y v) 1=y := rfl
omit [Ops M] [Model M] in
private theorem push2 {n : Nat} (x y z : M) (v : Fin n→M) : push x (push y (push z v)) 2=z := rfl
omit [Ops M] [Model M] in
private theorem push3 {n : Nat} (x y z w : M) (v : Fin n→M) : push x (push y (push z (push w v))) 3=w := rfl

private def cmpBoolCheck : PR 1 :=
  let v := two comparePR first second
  let yes := inc (.zero : PR 1)
  chooseZero v yes (eqIf v yes yes .zero)

private theorem cmpBoolExact (p : M) :
    at1 cmpBoolCheck p=Aperture.PRA.O ↔
      at2 comparePR (Packed.F p) (Packed.G p)=Z ∨
      at2 comparePR (Packed.F p) (Packed.G p)=Aperture.PRA.O := by
  unfold at1 cmpBoolCheck
  simp only [chooseE,twoE,incE,Equations.zero]
  change cond (at2 comparePR (Packed.F p) (Packed.G p)) Aperture.PRA.O _=Aperture.PRA.O ↔ _
  by_cases h : at2 comparePR (Packed.F p) (Packed.G p)=Z
  · rw [h,condZ]
    exact iff_of_true rfl (.inl rfl)
  · rw [condNZ h,eqIfE']
    simp only [twoE,incE,Equations.zero]
    change (if at2 comparePR (Packed.F p) (Packed.G p)=Aperture.PRA.O then Aperture.PRA.O else Z)=Aperture.PRA.O ↔ _
    by_cases he : at2 comparePR (Packed.F p) (Packed.G p)=Aperture.PRA.O
    · rw [ite_eq_left he]
      exact iff_of_true rfl (.inr he)
    · rw [ite_eq_right he]
      exact iff_of_false (fun e=>Equations.nz _ e.symm) (fun k=>k.elim h he)

theorem cmpBool (a b : M) : at2 comparePR a b=Z ∨ at2 comparePR a b=Aperture.PRA.O := by
  have all : ∀ w : M, at1 cmpBoolCheck w=Aperture.PRA.O := by
    apply strongBool1
    intro w ih
    apply (cmpBoolExact w).mpr
    let a := Packed.F w
    let b := Packed.G w
    have hw : pairN a b=w := decodePair w
    change at2 comparePR a b=Z ∨ at2 comparePR a b=Aperture.PRA.O
    have ih2 (x y : M) (ha : x<ₚ a) (hb : y<ₚ b) :
        at2 comparePR x y=Z ∨ at2 comparePR x y=Aperture.PRA.O := by
      have h := pairStrict ha hb
      rw [hw] at h
      have k := (cmpBoolExact (pairN x y)).mp (ih _ h)
      simpa only [fstPair,sndPair] using k
    rcases splitNode a with h|⟨i,x,t,h⟩
    · rcases splitNode b with e|⟨j,y,u,e⟩
      · rw [h,e,cmpZeroZero]; exact .inl rfl
      · rw [h,e,cmpZeroNode]; exact .inr rfl
    rcases splitNode b with e|⟨j,y,u,e⟩
    · rw [h,e,cmpNodeZero]; exact .inl rfl
    rw [h,e]
    rcases leOrLt i j with hij|hji
    · rcases ltOrEq hij with hil|hie
      · rw [compareHeadLT _ _ _ _ _ _ hil]; exact .inr rfl
      subst j
      by_cases ae : x=y
      · subst y; rw [cmpSameTail]
        exact ih2 t u (h.symm ▸ nodeTailLT _ _ _) (e.symm ▸ nodeTailLT _ _ _)
      · rw [cmpSameArg _ _ _ _ _ ae]
        exact ih2 x y (h.symm ▸ nodeArgLT _ _ _) (e.symm ▸ nodeArgLT _ _ _)
    · rw [compareHeadGT _ _ _ _ _ _ hji]; exact .inl rfl
  have h := (cmpBoolExact (pairN a b)).mp (all _)
  simpa only [fstPair,sndPair] using h

private def guardCheck : PR 2 :=
  let u : PR 2 := .proj 0
  let t := one first (.proj 1)
  let i := one second (.proj 1)
  chooseZero (three generatorPR t i u) (inc .zero) (two comparePR u t)

private theorem guardCheckValue (u t i : M) :
    at2 guardCheck u (pairN t i)=cond (at3 generatorPR t i u) Aperture.PRA.O (at2 comparePR u t) := by
  unfold guardCheck at2
  simp only [chooseE,threeE,twoE,oneE,fE,gE,Equations.proj,push0,push1,fstPair,sndPair,incE,Equations.zero]
  rfl

private theorem guardCheckExact (u t i : M) :
    at2 guardCheck u (pairN t i)=Aperture.PRA.O ↔
      (at3 generatorPR t i u≠Z → at2 comparePR u t=Aperture.PRA.O) := by
  rw [guardCheckValue]
  by_cases h : at3 generatorPR t i u=Z
  · rw [h,condZ]
    exact iff_of_true rfl (fun k=>False.elim (k rfl))
  · rw [condNZ h]
    exact ⟨fun k _=>k,fun k=>k h⟩

private theorem generatorCheckZero (t i : M) : at3 generatorCheck Z t i=Aperture.PRA.O := by
  unfold at3 generatorCheck
  rw [Equations.recZ,incE,Equations.zero]
  rfl

private theorem generatorCheckSucc (n t i : M) :
    at3 generatorCheck (S n) t i=cond (at3 generatorCheck n t i) Z (at2 guardCheck n (pairN t i)) := by
  unfold at3 generatorCheck generatorCheckStep
  rw [Equations.recS]
  simp only [chooseE,threeE,twoE,Equations.proj,push0,push1,push2,push3,incE,Equations.zero]
  rw [guardCheckValue]
  rfl

private theorem genCheckScan (n t i : M) :
    at3 generatorCheck n t i=cond (at2 (scan guardCheck) n (pairN t i)) Aperture.PRA.O Z := by
  refine Model.induction (fun n => at3 generatorCheck n t i=cond (at2 (scan guardCheck) n (pairN t i)) Aperture.PRA.O Z) (by unfold Aperture.PRA.cond; pra_matrix) ?_ ?_ n
  · rw [generatorCheckZero,scanZ,condZ]
  · intro x ih
    rw [generatorCheckSucc,ih,scanS]
    by_cases h : at2 (scan guardCheck) x (pairN t i)=Z
    · have ho : (Aperture.PRA.O : M)≠Z := Equations.nz Z
      rw [h,condZ,condNZ ho,condZ]
      by_cases he : at2 guardCheck x (pairN t i)=Aperture.PRA.O
      · rw [ite_eq_left he,condZ,he]
      · rw [ite_eq_right he,condS]
        have hz : at2 guardCheck x (pairN t i)=Z := by
          rw [guardCheckValue] at he ⊢
          by_cases hg : at3 generatorPR t i x=Z
          · rw [hg,condZ] at he; contradiction
          · rw [condNZ hg] at he ⊢
            exact (cmpBool x t).resolve_right he
        exact hz
    · rw [condNZ h,condZ,condNZ h,condNZ h]

theorem OPRModel (i t : M) :
    at2 OPR i t=Aperture.PRA.O ↔
      ∀ u, at3 generatorPR t i u≠Z → at2 comparePR u t=Aperture.PRA.O := by
  unfold at2 OPR
  simp only [threeE,incE,Equations.proj,push0,push1]
  change at3 generatorCheck (S t) t i=Aperture.PRA.O ↔ _
  rw [genCheckScan]
  have h : cond (at2 (scan guardCheck) (S t) (pairN t i)) Aperture.PRA.O Z=Aperture.PRA.O ↔
      at2 (scan guardCheck) (S t) (pairN t i)=Z := by
    by_cases e : at2 (scan guardCheck) (S t) (pairN t i)=Z
    · rw [e,condZ]; exact iff_of_true rfl rfl
    · rw [condNZ e]
      exact iff_of_false (fun k=>Equations.nz _ k.symm) e
  rw [h,scanIff]
  constructor
  · intro all u hu
    exact (guardCheckExact u t i).mp (all u (leTrans (generatorBound t i u hu) (leStep _))) hu
  · intro all u _
    exact (guardCheckExact u t i).mpr (all u)


private def monoCheck : PR 2 :=
  let t : PR 2 := .proj 0
  let i := one first (.proj 1)
  let j := one first (one second (.proj 1))
  let u := one second (one second (.proj 1))
  chooseZero (three generatorPR t j u) (inc .zero)
    (chooseZero (three generatorPR t i u) .zero (inc .zero))

private theorem monoCheckExact (t i j u : M) :
    at2 monoCheck t (pairN i (pairN j u))=Aperture.PRA.O ↔
      (at3 generatorPR t j u≠Z → at3 generatorPR t i u≠Z) := by
  unfold at2 monoCheck
  simp only [chooseE,threeE,oneE,fE,gE,Equations.proj,push0,push1,fstPair,sndPair,incE,Equations.zero]
  by_cases h : at3 generatorPR t j u=Z
  · rw [h,condZ]
    exact iff_of_true rfl (fun k=>False.elim (k rfl))
  · rw [condNZ h]
    by_cases e : at3 generatorPR t i u=Z
    · rw [e,condZ]
      exact iff_of_false (fun k=>Equations.nz _ k.symm) (fun k=>k h rfl)
    · rw [condNZ e]
      exact iff_of_true rfl (fun _=>e)

theorem generatorMono (t i j u : M) (hij : i≤ₚ j)
    (h : at3 generatorPR t j u≠Z) : at3 generatorPR t i u≠Z := by
  apply (monoCheckExact t i j u).mp _ h
  apply strongBool monoCheck (pairN i (pairN j u))
  intro x ih
  apply (monoCheckExact x i j u).mpr
  intro h
  rcases splitNode x with rfl|⟨k,a,s,rfl⟩
  · exact False.elim (h (generatorZeroM _ _))
  rw [generatorNodeM] at h ⊢
  by_cases ht : at3 generatorPR s j u=Z
  · rw [ite_eq_left ht] at h
    by_cases hs : at3 generatorPR s i u=Z
    · rw [ite_eq_left hs]
      by_cases hk : k<ₚ j
      · rw [ite_eq_left hk] at h
        exact False.elim (h rfl)
      · rw [ite_eq_right hk] at h
        have hl : ¬k<ₚ i := fun klt=>hk (leTrans klt hij)
        rw [ite_eq_right hl]
        by_cases he : a=u
        · rw [ite_eq_left he]; exact Equations.nz _
        · rw [ite_eq_right he] at h ⊢
          exact (monoCheckExact a i j u).mp (ih a (nodeArgLT _ _ _)) h
    · rw [ite_eq_right hs]; exact Equations.nz _
  · have hs := (monoCheckExact s i j u).mp (ih s (nodeTailLT _ _ _)) ht
    rw [ite_eq_right hs]
    exact Equations.nz _

theorem OPRMono (t i j : M) (hij : i≤ₚ j)
    (h : at2 OPR i t=Aperture.PRA.O) : at2 OPR j t=Aperture.PRA.O :=
  (OPRModel j t).mpr fun u hu => (OPRModel i t).mp h u (generatorMono t i j u hij hu)

theorem firstBelow (t i j u : M) (hij : i≤ₚ j)
    (h : at2 OPR i t=Aperture.PRA.O)
    (hu : at3 firstGeneratorPR t j u=Aperture.PRA.O) : at2 comparePR u t=Aperture.PRA.O :=
  (OPRModel i t).mp h u (generatorMono t i j u hij
    (generatorIncludesFirst t j u (fun e=>Equations.nz Z (hu.symm.trans e))))


private def nestedCheck (f : PR 3) : PR 2 :=
  let t : PR 2 := .proj 0
  let lo := one first (.proj 1)
  let hi := one first (one second (.proj 1))
  let u := one first (one second (one second (.proj 1)))
  let v := one second (one second (one second (.proj 1)))
  let yes := inc (.zero : PR 2)
  chooseZero (three f t hi u) yes
    (chooseZero (three f u lo v) yes
      (chooseZero (three f t lo v) .zero yes))

private def nestedParams (lo hi u v : M) := pairN lo (pairN hi (pairN u v))

private theorem nestedCheckExact (f : PR 3) (t lo hi u v : M) :
    at2 (nestedCheck f) t (nestedParams lo hi u v)=Aperture.PRA.O ↔
      (at3 f t hi u≠Z → at3 f u lo v≠Z → at3 f t lo v≠Z) := by
  unfold at2 nestedCheck nestedParams
  simp only [chooseE,threeE,oneE,fE,gE,Equations.proj,push0,push1,fstPair,sndPair,incE,Equations.zero]
  by_cases a : at3 f t hi u=Z
  · rw [a,condZ]; exact iff_of_true rfl (fun h=>False.elim (h rfl))
  · rw [condNZ a]
    by_cases b : at3 f u lo v=Z
    · rw [b,condZ]; exact iff_of_true rfl (fun _ h=>False.elim (h rfl))
    · rw [condNZ b]
      by_cases c : at3 f t lo v=Z
      · rw [c,condZ]
        exact iff_of_false (fun h=>Equations.nz _ h.symm) (fun h=>h a b rfl)
      · rw [condNZ c]
        exact iff_of_true rfl (fun _ _=>c)

theorem firstGeneratorNested (t lo hi u v : M) (lh : lo<ₚ hi)
    (h : at3 firstGeneratorPR t hi u≠Z) (k : at3 firstGeneratorPR u lo v≠Z) :
    at3 firstGeneratorPR t lo v≠Z := by
  apply (nestedCheckExact firstGeneratorPR t lo hi u v).mp _ h k
  apply strongBool (nestedCheck firstGeneratorPR) (nestedParams lo hi u v)
  intro x ih
  apply (nestedCheckExact firstGeneratorPR x lo hi u v).mpr
  intro h k
  rcases splitNode x with rfl|⟨j,a,s,rfl⟩
  · exact False.elim (h (firstGeneratorZeroM _ _))
  rw [firstGeneratorNodeM] at h ⊢
  by_cases hs : at3 firstGeneratorPR s hi u=Z
  · rw [ite_eq_left hs] at h
    by_cases hls : at3 firstGeneratorPR s lo v=Z
    · rw [ite_eq_left hls]
      by_cases hj : j=hi
      · subst j
        rw [ite_eq_left rfl] at h
        by_cases he : a=u
        · subst a
          rw [ite_eq_right (Ne.symm (ltNe lh)),ite_eq_left lh]
          exact k
        · rw [ite_eq_right he] at h; exact False.elim (h rfl)
      · rw [ite_eq_right hj] at h
        by_cases hjh : hi<ₚ j
        · rw [ite_eq_left hjh] at h
          have hlj : lo<ₚ j := leTrans lh (leTrans (leStep _) hjh)
          rw [ite_eq_right (Ne.symm (ltNe hlj)),ite_eq_left hlj]
          exact (nestedCheckExact firstGeneratorPR a lo hi u v).mp (ih a (nodeArgLT _ _ _)) h k
        · rw [ite_eq_right hjh] at h; exact False.elim (h rfl)
    · rw [ite_eq_right hls]; exact Equations.nz _
  · have hls := (nestedCheckExact firstGeneratorPR s lo hi u v).mp (ih s (nodeTailLT _ _ _)) hs k
    rw [ite_eq_right hls]; exact Equations.nz _

theorem generatorZeroNested (t u v : M)
    (h : at3 generatorPR t Z u≠Z) (k : at3 generatorPR u Z v≠Z) : at3 generatorPR t Z v≠Z := by
  apply (nestedCheckExact generatorPR t Z Z u v).mp _ h k
  apply strongBool (nestedCheck generatorPR) (nestedParams Z Z u v)
  intro x ih
  apply (nestedCheckExact generatorPR x Z Z u v).mpr
  intro h k
  rcases splitNode x with rfl|⟨j,a,s,rfl⟩
  · exact False.elim (h (generatorZeroM _ _))
  rw [generatorNodeM] at h ⊢
  have hj : ¬j<ₚ Z := noSuccZ j
  by_cases hs : at3 generatorPR s Z u=Z
  · rw [ite_eq_left hs,ite_eq_right hj] at h
    by_cases hvs : at3 generatorPR s Z v=Z
    · rw [ite_eq_left hvs,ite_eq_right hj]
      by_cases hav : a=v
      · rw [ite_eq_left hav]; exact Equations.nz _
      · rw [ite_eq_right hav]
        by_cases hau : a=u
        · subst a; exact k
        · rw [ite_eq_right hau] at h
          exact (nestedCheckExact generatorPR a Z Z u v).mp (ih a (nodeArgLT _ _ _)) h k
    · rw [ite_eq_right hvs]; exact Equations.nz _
  · have hvs := (nestedCheckExact generatorPR s Z Z u v).mp (ih s (nodeTailLT _ _ _)) hs k
    rw [ite_eq_right hvs]; exact Equations.nz _


theorem OPRBool (i t : M) : at2 OPR i t=Z ∨ at2 OPR i t=Aperture.PRA.O := by
  unfold at2 OPR
  simp only [threeE,incE,Equations.proj,push0,push1]
  change at3 generatorCheck (S t) t i=Z ∨ at3 generatorCheck (S t) t i=Aperture.PRA.O
  rw [genCheckScan]
  by_cases h : at2 (scan guardCheck) (S t) (pairN t i)=Z
  · rw [h,condZ]; exact .inr rfl
  · rw [condNZ h]; exact .inl rfl

#print axioms OPRBool
#print axioms generatorZeroNested
#print axioms firstGeneratorNested
#print axioms generatorMono
#print axioms OPRMono
#print axioms firstBelow
#print axioms cmpBool
#print axioms OPRModel
end ParameterFreeReaders.Buchholz.PRAModel
