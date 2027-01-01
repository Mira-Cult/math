import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressEquality
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID
/-- Initial ordinary source syntax, with one raw proof shared by a whole
family of truth valuations. It supports actual structural substitution
on raw source proofs, not substitution of mathematical rank evidence. -/
structure UniformInitial {V : Type} (B : Bank)
    (truth : V → Nat → List Nat → Bool) (Γ : Sequent) where
  raw : Proof
  initial : raw.initial
  valid : ∀ v,LogicalValid B (truth v) raw
  conclusion : (raw.sequent B).Sub Γ

namespace UniformInitial
variable {V : Type} {B : Bank} {truth : V → Nat → List Nat → Bool}
variable {Γ Δ : Sequent}

def ofParametric (v : V) (d : ParametricProof B truth Γ) : UniformInitial B truth Γ :=
  ⟨(d.instantiate v).compile,(d.instantiate v).compileInitial,
   fun w=>by rw [d.compileIndependent v w]; exact (d.instantiate w).compileCorrect.1,
   (d.instantiate v).compileCorrect.2⟩

def weaken (d : UniformInitial B truth Γ) (h : Γ.Sub Δ) : UniformInitial B truth Δ :=
  ⟨d.raw,d.initial,d.valid,Sequent.sub_trans d.conclusion h⟩

def subst (v : V) (hB : B.scoped) (d : UniformInitial B truth Γ) (f : Nat→NTerm) :
    UniformInitial B truth (Γ.map (Formula.subst f)) where
  raw := d.raw.subst f
  initial := d.raw.initialSubst f d.initial
  valid v := (Proof.initialLogicalSubst B hB (truth v) d.raw d.initial (d.valid v) f).1
  conclusion := by
    -- The sequent inclusion is syntactic; the checked lemma is uniform in truth.
    exact Sequent.sub_trans
      (Proof.initialLogicalSubst B hB (truth v) d.raw d.initial (d.valid v) f).2
      (Sequent.map_sub _ _ _ d.conclusion)

def identity (A : Formula) : UniformInitial B truth [A,A.neg] :=
  ⟨Proof.identity A,Proof.identityInitial _,fun v=>Proof.identityLogical B (truth v) A,
    Proof.identitySequent B A⟩

def cut (C : Formula) (x : UniformInitial B truth (C::Γ))
    (y : UniformInitial B truth (C.neg::Γ)) : UniformInitial B truth Γ where
  raw := Proof.orientedCut C x.raw y.raw
  initial := by
    unfold Proof.orientedCut
    split
    · exact ⟨y.initial,x.initial⟩
    · exact ⟨x.initial,y.initial⟩
  valid v := by
    unfold Proof.orientedCut
    split
    · rename_i h
      exact ⟨C.swapCutValid h,y.valid v,x.valid v⟩
    · rename_i h
      exact ⟨C.notSwapCutValid (by cases he:C.swapCut <;> simp_all),x.valid v,y.valid v⟩
  conclusion := by
    unfold Proof.orientedCut
    split
    · change ((y.raw.sequent B).remove [C.neg]++(x.raw.sequent B).remove [C.neg.neg]).Sub Γ
      rw [Formula.neg_neg]
      exact Sequent.sub_append (Sequent.eliminateMinor y.conclusion) (Sequent.eliminateMinor x.conclusion)
    · change ((x.raw.sequent B).remove [C]++(y.raw.sequent B).remove [C.neg]).Sub Γ
      exact Sequent.sub_append (Sequent.eliminateMinor x.conclusion) (Sequent.eliminateMinor y.conclusion)

def conj (A D : Formula) (x : UniformInitial B truth (A::Γ))
    (y : UniformInitial B truth (D::Γ)) : UniformInitial B truth (.conj A D::Γ) where
  raw := .conj A D x.raw y.raw
  initial := ⟨x.initial,y.initial⟩
  valid v := ⟨x.valid v,y.valid v⟩
  conclusion := by
    intro p hp
    rcases List.mem_cons.mp hp with hp|hp
    · exact List.mem_cons.mpr (Or.inl hp)
    · exact List.mem_cons.mpr (Or.inr (Sequent.sub_append
        (Sequent.eliminateMinor x.conclusion) (Sequent.eliminateMinor y.conclusion) p hp))

def disj (A D : Formula) (right : Bool)
    (d : UniformInitial B truth ((if right then D else A)::Γ)) :
    UniformInitial B truth (.disj A D::Γ) where
  raw := .disj A D right d.raw
  initial := d.initial
  valid := d.valid
  conclusion := by
    intro p hp
    rcases List.mem_cons.mp hp with hp|hp
    · exact List.mem_cons.mpr (Or.inl hp)
    · exact List.mem_cons.mpr (Or.inr (Sequent.eliminateMinor d.conclusion p hp))

def all (A : Formula) (d : UniformInitial B truth (A::Γ.map (Formula.rename Nat.succ))) :
    UniformInitial B truth (.all A::Γ) where
  raw := .all A d.raw
  initial := d.initial
  valid v := by
    refine ⟨d.initial,d.valid v,?_⟩
    intro hs
    obtain ⟨p,hp,hv⟩ := List.mem_flatMap.mp hs
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (Sequent.eliminateMinor d.conclusion p hp)
    exact q.renameShiftFresh hv
  conclusion := by
    intro p hp
    rcases List.mem_cons.mp hp with hp|hp
    · exact List.mem_cons.mpr (Or.inl hp)
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (Sequent.eliminateMinor d.conclusion q hq)
      rw [Formula.renameShiftDrop]
      exact List.mem_cons.mpr (Or.inr ha)

def ex (A : Formula) (t : NTerm) (d : UniformInitial B truth (A.at t::Γ)) :
    UniformInitial B truth (.ex A::Γ) where
  raw := .ex A t d.raw
  initial := d.initial
  valid := d.valid
  conclusion := by
    intro p hp
    rcases List.mem_cons.mp hp with hp|hp
    · exact List.mem_cons.mpr (Or.inl hp)
    · exact List.mem_cons.mpr (Or.inr (Sequent.eliminateMinor d.conclusion p hp))

#print axioms subst
#print axioms all
end UniformInitial
end ParameterFreeReaders.Buchholz.ID
