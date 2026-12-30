import FiniteOrderCollapsing.Structural.OperatorCertificate
namespace FiniteTrace.GradeZeroProjection
open Aperture.Tier
/-- Erase precisely the inactive higher-kind annotations at ceiling zero.
    The output uses the original type datatype but only its System F fragment. -/
def project : Ty → Ty
  | .ground => .ground
  | .var i => .var i
  | .arr a b => .arr (project a) (project b)
  | .all 0 a => .all 0 (project a)
  | .all (_+1) a => project a
  | .app _ _ _ => .ground

theorem renameLow (a : Ty) (r s : Rename) (h : r 0 = s 0) :
    project (rename r a) = project (rename s a) := by
  induction a generalizing r s with
  | ground | var | app => simp_all [project,rename]
  | arr a b ia ib => simp [project,rename,ia r s h,ib r s h]
  | all j a ih =>
    cases j with
    | zero =>
      simp only [rename,project]
      rw [ih (lift r 0) (lift s 0) (by simp [lift,h])]
    | succ j =>
      simp only [rename,project]
      exact ih (lift r (j+1)) (lift s (j+1)) (by simp [lift,h])

theorem renameProject (a : Ty) (r : Rename) :
    project (rename r a) = rename r (project a) := by
  induction a generalizing r with
  | ground | var | app => rfl
  | arr a b ia ib => simp [project,rename,ia,ib]
  | all j a ih =>
    cases j with
    | zero => simp [project,rename,ih]
    | succ j =>
      change project (rename (lift r (j+1)) a) = rename r (project a)
      rw [renameLow a (lift r (j+1)) r (by simp [lift])]
      exact ih r

theorem projectInactive (a : Ty) (j : Nat) :
    project (rename (bump (j+1)) a) = project a := by
  induction a generalizing j with
  | ground | var | app => rfl
  | arr a b ia ib => simp [project,rename,ia,ib]
  | all k a ih =>
    cases k with
    | zero =>
      simp only [rename,project]
      rw [renameLow a (lift (bump (j+1)) 0) (bump (j+1)) (by
        funext i; cases i <;> simp [lift,bump,up])]
      rw [ih]
    | succ k =>
      change project (rename (lift (bump (j+1)) (k+1)) a) = project a
      rw [renameLow a (lift (bump (j+1)) (k+1)) (bump (j+1)) (by simp [lift])]
      exact ih j

theorem instantiate0 (a u : Ty) (c : Nat) :
    project (inst 0 c a u) = inst 0 c (project a) (project u) := by
  induction u generalizing a c with
  | ground => rfl
  | var i =>
    simp only [inst,splice,ite_true,project]
    split <;> rfl
  | arr u v iu iv =>
    change project (.arr (inst 0 c a u) (inst 0 c a v)) =
      .arr (inst 0 c (project a) (project u)) (inst 0 c (project a) (project v))
    simp [project,iu,iv]
  | app j f u ih => rfl
  | all j u ih =>
    cases j with
    | zero =>
      change Ty.all 0 (project (inst 0 (c+1) (rename (bump 0) a) u)) =
        Ty.all 0 (inst 0 (c+1) (rename (bump 0) (project a)) (project u))
      rw [ih,renameProject]
    | succ j =>
      change project (inst 0 c (rename (bump (j+1)) a) u) =
        inst 0 c (project a) (project u)
      rw [ih,projectInactive]

#print axioms renameLow
#print axioms renameProject
#print axioms projectInactive
#print axioms instantiate0

open FiniteTrace.OperatorCertificate (Cert infer source)
def projectCert : Cert → Cert
  | .var i => .var i
  | .lam a b => .lam (project a) (projectCert b)
  | .app f x => .app (projectCert f) (projectCert x)
  | .draw => .draw
  | .gen 0 b => .gen 0 (projectCert b)
  | .gen (_+1) b => projectCert b
  | .spec j a b => .spec j (project a) (projectCert b)

theorem sourceProject (e : Cert) : source (projectCert e) = source e := by
  induction e with
  | var | draw => rfl
  | lam a b ih => simp [projectCert,source,ih]
  | app f x ihf ihx => simp [projectCert,source,ihf,ihx]
  | gen j b ih => cases j <;> simp [projectCert,source,ih]
  | spec j a b ih => simp [projectCert,source,ih]

theorem inferProject (e : Cert) (Γ : List Ty) (a : Ty)
    (h : infer 0 Γ e = some a) :
    infer 0 (Γ.map project) (projectCert e) = some (project a) := by
  induction e generalizing Γ a with
  | var i =>
    simp only [infer] at h
    simp [projectCert,infer,List.getElem?_map,h]
  | lam u b ih =>
    simp only [infer] at h
    cases e : infer 0 (u::Γ) b <;> simp_all
    rename_i v
    subst a
    simpa [projectCert,infer,project] using congrArg (Option.map (Ty.arr (project u))) (ih _ _ e)
  | app f x ihf ihx =>
    simp only [infer] at h
    cases ef : infer 0 Γ f <;> simp [ef] at h
    rename_i af
    cases ex : infer 0 Γ x <;> simp [ex] at h
    rename_i ax
    cases af <;> simp_all
    rename_i p q
    obtain ⟨rfl,rfl⟩ := h
    simp [projectCert,infer,ihf _ _ ef,ihx _ _ ex,project]
  | draw =>
    simp [infer] at h
    subst a
    rfl
  | gen j b ih =>
    simp only [infer] at h
    split at h
    · rename_i hv
      cases e : infer 0 (Γ.map (rename (bump j))) b <;> simp [e] at h
      rename_i v
      subst a
      have hp := ih _ _ e
      cases j with
      | zero =>
        simp [List.map_map,Function.comp_def,renameProject] at hp
        simp [projectCert,infer,sourceProject,hv,hp,project,List.map_map,Function.comp_def]
      | succ j =>
        simpa [projectCert,project,List.map_map,Function.comp_def,projectInactive] using hp
    · contradiction
  | spec j x b ih =>
    simp only [infer] at h
    cases e : infer 0 Γ b <;> simp [e] at h
    rename_i u
    cases u <;> simp_all
    rename_i k t
    obtain ⟨⟨rfl,hj⟩,rfl⟩ := h
    have : k=0 := hj
    subst k
    simp [projectCert,infer,ih _ _ e,project,instantiate0]
#print axioms sourceProject
#print axioms inferProject
end FiniteTrace.GradeZeroProjection

namespace FiniteTrace.GradeZeroProjection
open Aperture.Tier
open FiniteTrace.OperatorCertificate (Cert infer source)
def typeF : Ty → Bool
  | .ground | .var _ => true
  | .arr a b => typeF a && typeF b
  | .all 0 a => typeF a
  | .all (_+1) _ | .app _ _ _ => false

theorem projectTypeF (a : Ty) : typeF (project a) = true := by
  induction a with
  | ground | var | app => rfl
  | arr a b ihf ihx => simp [project,typeF,ihf,ihx]
  | all j a ih => cases j <;> simpa [project,typeF]

def certF : Cert → Bool
  | .var _ | .draw => true
  | .lam a b => typeF a && certF b
  | .app f x => certF f && certF x
  | .gen 0 b => certF b
  | .spec 0 a b => typeF a && certF b
  | .gen (_+1) _ | .spec (_+1) _ _ => false

theorem noHigh {e : Cert} {Γ : List Ty} {a : Ty}
    (h : infer 0 Γ e = some a) : certF (projectCert e) = true := by
  induction e generalizing Γ a with
  | var | draw => rfl
  | lam u b ih =>
    simp only [infer] at h
    cases e : infer 0 (u::Γ) b <;> simp_all
    simp [projectCert,certF,projectTypeF,ih e]
  | app f x ihf ihx =>
    simp only [infer] at h
    cases ef : infer 0 Γ f <;> simp [ef] at h
    rename_i af
    cases ex : infer 0 Γ x <;> simp [ex] at h
    simp [projectCert,certF,ihf ef,ihx ex]
  | gen j b ih =>
    simp only [infer] at h
    split at h
    · rename_i hv
      cases e : infer 0 (Γ.map (rename (bump j))) b <;> simp [e] at h
      cases j <;> simp [projectCert,certF,ih e]
    · contradiction
  | spec j x b ih =>
    simp only [infer] at h
    cases e : infer 0 Γ b <;> simp [e] at h
    rename_i u
    cases u <;> simp_all
    rename_i k t
    obtain ⟨⟨rfl,hj⟩,rfl⟩ := h
    subst k
    simp [projectCert,certF,projectTypeF,ih e]

/-- Every actually admitted grade-zero certificate has a certificate with
    precisely System F type constructors, with exactly the same executable
    source. This does not rely on a separate source proof extractor. -/
theorem certErasure (e : Cert) {a : Ty} (h : infer 0 [] e = some a) :
    certF (projectCert e) = true ∧ infer 0 [] (projectCert e) = some (project a)
    ∧ source (projectCert e) = source e :=
  ⟨noHigh h,inferProject e [] a h,sourceProject e⟩

#print axioms projectTypeF
#print axioms noHigh
#print axioms certErasure
end FiniteTrace.GradeZeroProjection
