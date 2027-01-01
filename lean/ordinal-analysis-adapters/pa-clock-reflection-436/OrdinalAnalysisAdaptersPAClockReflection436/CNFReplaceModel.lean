import OrdinalAnalysisAdaptersPAClockReflection436.LiteralFundDomain
/-! Replace a terminal CNF exponent by an ordered lower word: exact
prefix compatibility, validity and strictness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace BeeperPA.Ordinal.Coding.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows
open Aperture.Bridge Aperture.Code
open OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open Aperture.PRA.LiteralDiagonal.Model
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

theorem appendLess (p a b : M) (h : lessM a b=O) : lessM (appendM p a) (appendM p b)=O := by
  -- The actual induction uses the two arbitrary parameters a,b packed.
  let test : PR 2 := two rawLess (two appendPR (.proj 0) (one first (.proj 1))) (two appendPR (.proj 0) (one second (.proj 1)))
  have ex (i : M) : at2 test i (pairN a b)=lessM (appendM i a) (appendM i b) := by
    unfold at2 test
    simp only [twoE,oneE,fE,gE,Equations.proj]
    change lessM (appendM i (F (pairN a b))) (appendM i (G (pairN a b))) = _
    rw [fstPair,sndPair]
  rw [←ex]
  apply strongBool
  intro i ih
  rw [ex]
  rcases splitWord i with iz|⟨e,r,ic⟩
  · rw [iz,appendZero,appendZero];exact h
  · rw [ic,appendCons,appendCons,lessCons,ite_eq_left rfl]
    exact (ex r) ▸ ih r (ic ▸ consGrows e r)

theorem replaceDomain (k p a t : M)
    (hp : domainM (S k) (appendM p (consN a Z))=O)
    (ht : domainM (S k) t=O)
    (lt : lessM t (consN a Z)=O) :
    domainM (S k) (appendM p t)=O := by
  let test : PR 2 :=
    let p := PR.proj (0:Fin 2)
    let a := one first (.proj 1)
    let u := one second (.proj 1)
    let k := one first u
    let t := one second u
    eqIf (two domainCode (inc k) (two appendPR p (inc (pair a .zero)))) (constant 1)
      (two domainCode (inc k) (two appendPR p t)) (constant 1)
  have ex (i : M) : at2 test i (pairN a (pairN k t))=O ↔
      (domainM (S k) (appendM i (consN a Z))=O → domainM (S k) (appendM i t)=O) := by
    unfold at2 test
    simp only [eqIfE',twoE,oneE,gE,fE,Equations.proj,incE,pairE,Equations.zero,constE]
    change (if domainM (S (F (G (pairN a (pairN k t))))) (appendM i (consN (F (pairN a (pairN k t))) Z))=O then domainM (S (F (G (pairN a (pairN k t))))) (appendM i (G (G (pairN a (pairN k t))))) else O)=O ↔ _
    rw [fstPair,sndPair,fstPair,sndPair]
    by_cases hd : domainM (S k) (appendM i (consN a Z))=O
    · rw [ite_eq_left hd];exact ⟨fun x _=>x,fun x=>x hd⟩
    · rw [ite_eq_right hd];exact ⟨fun _ bad=>False.elim (hd bad),fun _=>rfl⟩
  apply (ex p).mp _ hp
  apply strongBool
  intro i ih
  apply (ex i).mpr
  intro hi
  rcases splitWord i with iz|⟨e,r,ic⟩
  · rw [iz,appendZero];exact ht
  · rw [ic,appendCons] at hi ⊢
    obtain ⟨he,hr,ho⟩ := (domainConsIff _ _ _).mp hi
    have hnew := (ex r).mp (ih r (ic ▸ consGrows e r)) hr
    apply (domainConsIff _ _ _).mpr
    refine ⟨he,hnew,?_⟩
    by_cases rz : r=Z
    · rw [rz,appendZero] at ho ⊢
      by_cases tz : t=Z
      · exact .inl tz
      · have low := headBound t (consN a Z) tz (Equations.nz _) lt
        rw [headCons] at low
        have old := ho.resolve_left (Equations.nz _)
        rw [headCons] at old
        exact .inr (leLower _ _ _ old (low.imp Eq.symm id))
    · exact .inr (by
        rw [appendHead r t rz,← appendHead r (consN a Z) rz]
        exact ho.resolve_left (appendNonzero _ _ rz))

#print axioms appendLess
#print axioms replaceDomain
end BeeperPA.Ordinal.Coding.Model
