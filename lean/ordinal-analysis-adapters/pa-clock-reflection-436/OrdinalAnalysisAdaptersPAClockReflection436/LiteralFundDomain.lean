import OrdinalAnalysisAdaptersPAClockReflection436.LiteralFundOrder

/-! Exact depth-bounded CNF domain preservation for the authored
fundamental sequence, in arbitrary PRA models. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows
open Aperture.Bridge Aperture.Code
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

theorem copiesHead (n a r : M) : head (copiesM (S n) a r)=a := by
  rw [copiesSucc,headCons]

theorem headBound (a b : M) (ha : a≠Z) (hb : b≠Z) (lt : lessM a b=O) :
    head a=head b ∨ lessM (head a) (head b)=O := by
  rw [consParts a ha,consParts b hb,lessCons] at lt
  change (if head a=head b then lessM (tail a) (tail b) else lessM (head a) (head b))=O at lt
  by_cases h : head a=head b
  · exact .inl h
  · rw [ite_eq_right h] at lt
    exact .inr lt

theorem leLower (a b c : M) (h : lessM a b=Z) (l : b=c ∨ lessM c b=O) :
    lessM a c=Z := by
  rcases l with rfl|lt
  · exact h
  · rcases lessBoolean a c with hz|ho
    · exact hz
    · exact False.elim (Equations.nz _ ((lessTrans a c b ho lt).symm.trans h))

theorem copiesDomain (k a n : M) (ha : domainM k a=O) :
    domainM (S k) (copiesM n a Z)=O := by
  apply Model.induction (fun n=>domainM (S k) (copiesM n a Z)=O) (by unfold domainM copiesM;pra_matrix)
  · rw [copiesZero];exact zeroDomain _
  · intro i ih
    rw [copiesSucc]
    apply (domainConsIff _ _ _).mpr
    refine ⟨ha,ih,?_⟩
    rcases casesZS i with iz|⟨j,ic⟩
    · rw [iz,copiesZero];exact .inl rfl
    · rw [ic,copiesHead];exact .inr (lessIrreflexive _)

theorem fundDomain (k : Nat) (a n : M) (h : domainM (lit k) a=O) :
    domainM (lit k) (fundM a n)=O := by
  induction k generalizing a with
  | zero =>
    have e := domainZeroOnly a h
    rw [e,fundZero];exact zeroDomain _
  | succ k ih =>
    let p : PR 2 := eqIf (two domainCode (constant (k+1)) (.proj 0)) (constant 1)
      (two domainCode (constant (k+1)) (one second (two dataPR (.proj 0) (.proj 1)))) (constant 1)
    have ex (i : M) : at2 p i n=O ↔ (domainM (lit (k+1)) i=O→domainM (lit (k+1)) (fundM i n)=O) := by
      unfold at2 p
      simp only [eqIfE',twoE,oneE,gE,constE,Equations.proj]
      change (if domainM (lit (k+1)) i=O then domainM (lit (k+1)) (fundM i n) else O)=O ↔ _
      by_cases d : domainM (lit (k+1)) i=O
      · rw [ite_eq_left d];exact ⟨fun x _=>x,fun x=>x d⟩
      · rw [ite_eq_right d];exact ⟨fun _ d'=>False.elim (d d'),fun _=>rfl⟩
    apply (ex a).mp _ h
    apply strongBool
    intro i prev
    apply (ex i).mpr
    intro hi
    rcases splitWord i with iz|⟨e,r,ic⟩
    · rw [iz,fundZero];exact zeroDomain _
    · rw [ic] at hi ⊢
      change domainM (S (lit k)) (consN e r)=O at hi
      obtain ⟨he,hr,hord⟩ := (domainConsIff _ _ _).mp hi
      change domainM (S (lit k)) (fundM (consN e r) n)=O
      rw [fundCons]
      by_cases rz : r=Z
      · rw [ite_eq_left rz]
        by_cases ez : e=Z
        · rw [ite_eq_left ez];exact zeroDomain _
        · rw [ite_eq_right ez]
          have hf := ih e he
          by_cases bs : succM e n=Z
          · rw [ite_eq_left bs];exact (domainConsIff _ _ _).mpr ⟨hf,zeroDomain _,.inl rfl⟩
          · rw [ite_eq_right bs];exact copiesDomain _ _ _ hf
      · rw [ite_eq_right rz]
        have hfr := (ex r).mp (prev r (ic ▸ consGrows e r)) hr
        apply (domainConsIff _ _ _).mpr
        refine ⟨he,hfr,?_⟩
        by_cases fz : fundM r n=Z
        · exact .inl fz
        · exact .inr (leLower _ _ _ (hord.resolve_left rz) ((headBound _ _ fz rz (fundDrop _ _ rz)).imp Eq.symm id))

#print axioms copiesDomain
#print axioms fundDomain
end Aperture.PRA.LiteralDiagonal.Model
