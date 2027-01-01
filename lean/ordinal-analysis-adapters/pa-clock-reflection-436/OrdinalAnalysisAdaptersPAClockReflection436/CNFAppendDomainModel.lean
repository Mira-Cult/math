import OrdinalAnalysisAdaptersPAClockReflection436.CNFAppendModel

/-! Original native CNF domain closure for the prefix extension jump.
All iterations and domain tests are the actual numerical programs. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace BeeperPA.Ordinal.Coding.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Bridge Aperture.Code
open OrdinalProperties.Goodstein.Model OrdinalProperties.Goodstein.Coded
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

def appendAssocTest : PR 2 :=
  let p := PR.proj (0:Fin 2)
  let t := one first (.proj 1)
  let u := one second (.proj 1)
  eqIf (two appendPR (two appendPR p t) u) (two appendPR p (two appendPR t u)) (constant 1) .zero
private theorem appendAssocIff (p t u : M) : at2 appendAssocTest p (pairN t u)=O ↔ appendM (appendM p t) u=appendM p (appendM t u) := by
  unfold at2 appendAssocTest
  simp only [eqIfE',twoE,oneE,Equations.proj,constE,Equations.zero,fE,gE]
  change (if appendM (appendM p (F (pairN t u))) (G (pairN t u))=appendM p (appendM (F (pairN t u)) (G (pairN t u))) then O else Z)=O ↔ _
  rw [fstPair,sndPair]
  split <;> simp_all [show (Z:M)≠O from fun h=>Equations.nz _ h.symm]

theorem appendAssoc (p t u : M) : appendM (appendM p t) u=appendM p (appendM t u) := by
  apply (appendAssocIff ..).mp
  apply strongBool
  intro p ih
  apply (appendAssocIff ..).mpr
  rcases splitWord p with z|⟨e,r,pc⟩
  · rw [z,appendZero,appendZero]
  · rw [pc,appendCons,appendCons,appendCons,(appendAssocIff ..).mp (ih r (pc ▸ consGrows e r))]

theorem appendNonzero (p t : M) (hp : p≠Z) : appendM p t≠Z := by
  rw [consParts p hp,appendCons];exact Equations.nz _

theorem appendHead (p t : M) (hp : p≠Z) : head (appendM p t)=head p := by
  nth_rewrite 1 [consParts p hp]
  rw [appendCons,headCons]
  rfl

/-- Exact legal-cons closure for the existing depth-bounded CNF domain. -/
theorem domainConsIff (j e r : M) : domainM (S j) (consN e r)=O ↔
    domainM j e=O ∧ domainM (S j) r=O ∧ (r=Z ∨ lessM e (head r)=Z) := by
  constructor
  · intro h
    obtain ⟨he,hr⟩ := domainConsParts e r j h
    exact ⟨he,hr,(validParts _ _ ((domainCheckIff _ _).mp h).1).2.2⟩
  · rintro ⟨he,hr,hord⟩
    obtain ⟨ve,de⟩ := (domainCheckIff _ _).mp he
    obtain ⟨vr,dr⟩ := (domainCheckIff _ _).mp hr
    apply (domainCheckIff _ _).mpr
    refine ⟨?_,(depthConsLe _ _ _).mpr ⟨leSucc de,dr⟩⟩
    rw [validCons,ve,vr,ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_right (show (O:M)≠Z from Equations.nz _)]
    rcases hord with rz|ho
    · rw [ite_eq_left rz]
    · change lessM e (F (P r))=Z at ho
      rw [ite_eq_left ho];split <;> rfl

private def appendDomainTest : PR 2 :=
  let p := PR.proj (0:Fin 2)
  let j := one first (.proj 1)
  let t := one second (.proj 1)
  let c := constant 1
  eqIf (two domainCode (inc j) (two appendPR p t)) c
    (eqIf (two domainCode (inc j) p) c (two domainCode (inc j) t) .zero) c
private theorem appendDomainIff (p t j : M) : at2 appendDomainTest p (pairN j t)=O ↔
    (domainM (S j) (appendM p t)=O → domainM (S j) p=O ∧ domainM (S j) t=O) := by
  unfold at2 appendDomainTest
  simp only [eqIfE',twoE,incE,oneE,Equations.proj,constE,Equations.zero,fE,gE]
  change (if domainM (S (F (pairN j t))) (appendM p (G (pairN j t)))=O then
    if domainM (S (F (pairN j t))) p=O then domainM (S (F (pairN j t))) (G (pairN j t)) else Z else O)=O ↔ _
  rw [fstPair,sndPair]
  by_cases h : domainM (S j) (appendM p t)=O <;> by_cases h' : domainM (S j) p=O <;> simp [h,h',show (Z:M)≠O from fun k=>Equations.nz _ k.symm]

/-- Both prefix and suffix remain in the actual depth-bounded domain. -/
theorem appendDomainParts (p t j : M) (h : domainM (S j) (appendM p t)=O) : domainM (S j) p=O ∧ domainM (S j) t=O := by
  have all : ∀ p : M, at2 appendDomainTest p (pairN j t)=O := by
    apply strongBool
    intro p ih
    apply (appendDomainIff p t j).mpr
    intro h
    rcases splitWord p with z|⟨a,r,pc⟩
    · rw [z,appendZero] at h
      rw [z];exact ⟨zeroDomain _,h⟩
    · rw [pc,appendCons] at h
      obtain ⟨ha,hr,ho⟩ := (domainConsIff j _ _).mp h
      have sub := (appendDomainIff r t j).mp (ih r (pc ▸ consGrows a r)) hr
      refine ⟨?_,sub.2⟩
      rw [pc,domainConsIff]
      refine ⟨ha,sub.1,?_⟩
      by_cases z:r=Z
      · exact .inl z
      · exact .inr (by rw [←appendHead r t z];exact ho.resolve_left (appendNonzero _ _ z))
  exact (appendDomainIff ..).mp (all p) h

-- The finite prefix p++[d] is obtained by removing the final tail, not
-- by replacing any earlier exponent or using a host ordinal operation.
def shortenTest : PR 2 :=
  let p := PR.proj (0:Fin 2)
  let j := one first (.proj 1)
  let d := one first (one second (.proj 1))
  let r := one second (one second (.proj 1))
  let c := constant 1
  eqIf (two domainCode (inc j) (two appendPR p (inc (pair d r)))) c
    (two domainCode (inc j) (two appendPR p (inc (pair d .zero)))) c
private theorem shortenIff (p j d r : M) : at2 shortenTest p (pairN j (pairN d r))=O ↔
    (domainM (S j) (appendM p (consN d r))=O → domainM (S j) (appendM p (consN d Z))=O) := by
  unfold at2 shortenTest
  simp only [eqIfE',twoE,oneE,incE,Equations.proj,constE,Equations.zero,pairE,fE,gE]
  change (if domainM (S (F (pairN j (pairN d r)))) (appendM p (consN (F (G (pairN j (pairN d r)))) (G (G (pairN j (pairN d r))))))=O then
    domainM (S (F (pairN j (pairN d r)))) (appendM p (consN (F (G (pairN j (pairN d r)))) Z)) else O)=O ↔ _
  simp only [fstPair,sndPair]
  split <;> simp_all

theorem appendShorten (p j d r : M) (h : domainM (S j) (appendM p (consN d r))=O) : domainM (S j) (appendM p (consN d Z))=O := by
  have all : ∀ p : M, at2 shortenTest p (pairN j (pairN d r))=O := by
    apply strongBool
    intro p ih
    apply (shortenIff p j d r).mpr
    intro h
    rcases splitWord p with z|⟨a,s,pc⟩
    · rw [z,appendZero] at h ⊢
      exact (domainConsIff _ _ _).mpr ⟨(domainConsParts d r j h).1,zeroDomain _,.inl rfl⟩
    · rw [pc,appendCons] at h ⊢
      obtain ⟨ha,hs,ho⟩ := (domainConsIff j _ _).mp h
      have recH := (shortenIff s j d r).mp (ih s (pc ▸ consGrows a s)) hs
      apply (domainConsIff _ _ _).mpr
      refine ⟨ha,recH,?_⟩
      by_cases z : s=Z
      · rw [z,appendZero] at ho ⊢
        refine .inr ?_
        rw [headCons]
        have v := ho.resolve_left (Equations.nz _)
        rwa [headCons] at v
      · refine .inr ?_
        rw [appendHead _ _ z]
        have v := ho.resolve_left (appendNonzero _ _ z)
        rwa [appendHead _ _ z] at v
  exact (shortenIff ..).mp (all p) h

/-- Membership below a one-exponent word is exactly a head comparison. -/
theorem oneCut (d r e : M) : lessM (consN d r) (consN e Z)=O ↔ lessM d e=O := by
  rw [lessCons]
  by_cases h:d=e
  · rw [h,ite_eq_left rfl,lessZeroRight,lessIrreflexive]
  · rw [ite_eq_right h]

/-- Every valid tail of a CNF below [e] is still below [e]. -/
theorem tailBelow (d r e : M) (v : validM (consN d r)=O) (h : lessM (consN d r) (consN e Z)=O) : lessM r (consN e Z)=O := by
  have de := (oneCut d r e).mp h
  by_cases z:r=Z
  · rw [z];exact lessZeroLeft _ (Equations.nz _)
  · let b:=head r;let s:=tail r
    have rc : r=consN b s := consParts r z
    have db := (validParts d r v).2.2.resolve_left z
    have be : lessM b e=O := by
      by_cases e':d=b
      · rwa [←e']
      · have t:=pairOrderM d b
        rw [PairOrder,ite_eq_right e'] at t
        rcases t with f|g
        · exact False.elim (Equations.nz _ ((f.1.symm.trans db)))
        · exact lessTrans _ _ _ g.2 de
    rw [rc];exact (oneCut _ _ _).mpr be

#print axioms appendAssoc
#print axioms appendDomainParts
#print axioms appendShorten
#print axioms tailBelow
end BeeperPA.Ordinal.Coding.Model
