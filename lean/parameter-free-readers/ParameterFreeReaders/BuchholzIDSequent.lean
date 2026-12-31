import ParameterFreeReaders.BuchholzIDSubstitution
import ParameterFreeReaders.BuchholzIDHead

namespace ParameterFreeReaders.Buchholz.ID

def Sequent.Sub (Γ Δ : Sequent) : Prop := ∀ p∈Γ,p∈Δ

theorem Sequent.mem_remove {p : Formula} {Γ Δ : Sequent} :
    p∈Γ.remove Δ ↔ p∈Γ ∧ p∉Δ := by simp [remove]

theorem Sequent.remove_sub (Γ Δ : Sequent) : (Γ.remove Δ).Sub Γ :=
  fun _ h => (mem_remove.mp h).1

theorem Sequent.sub_trans {Γ Δ Ξ : Sequent} (h : Γ.Sub Δ) (g : Δ.Sub Ξ) :
    Γ.Sub Ξ := fun p hp=>g p (h p hp)

theorem Sequent.sub_append {Γ Δ Ξ : Sequent} (h : Γ.Sub Ξ) (g : Δ.Sub Ξ) :
    (Γ++Δ).Sub Ξ := by
  intro p hp
  rcases List.mem_append.mp hp with h₁|h₂
  · exact h p h₁
  · exact g p h₂

theorem Formula.shiftParams_drop (A : Formula) :
    A.shiftParams.rename (renLift dropRen)=A := by
  rw [Formula.shiftParams,Formula.rename_comp]
  have he : renLift dropRen ∘ renLift Nat.succ=id := by
    funext n; cases n <;> rfl
  rw [he,Formula.rename_id]

theorem Formula.inductionStepInstance (F : Formula) (n : Nat) :
    (F.shiftParams.at (.succ (.var 0))).at (.num n)=F.at (.num (n+1)) := by
  simp only [Formula.shiftParams,Formula.at,Formula.rename_subst,Formula.subst_comp]
  congr 1
  funext k
  cases k <;> rfl

theorem Proof.identitySequent (B : Bank) (p : Formula) :
    ((Proof.identity p).sequent B).Sub [p,p.neg] := by
  induction p with
  | arith => intro q h; exact h
  | row => intro q h; exact h
  | conj A C ia ic =>
    intro q h
    simp only [Proof.identity,Proof.sequent,Formula.neg,List.mem_cons,List.mem_append,Sequent.mem_remove,List.mem_nil_iff,or_false] at h ⊢
    rcases h with h|⟨h,hn⟩|⟨h,hn⟩
    · exact Or.inl h
    · rcases h with h|⟨h,hn'⟩
      · exact Or.inr h
      · have hh := ia q h
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hh
        rcases hh with rfl|rfl <;> contradiction
    · rcases h with h|⟨h,hn'⟩
      · exact Or.inr h
      · have hh := ic q h
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hh
        rcases hh with rfl|rfl <;> contradiction
  | disj A C ia ic =>
    intro q h
    simp only [Proof.identity,Proof.sequent,Formula.neg,List.mem_cons,List.mem_append,Sequent.mem_remove,List.mem_nil_iff,or_false] at h ⊢
    rcases h with h|⟨h,hn⟩|⟨h,hn⟩
    · exact Or.inr h
    · rcases h with h|⟨h,hn'⟩
      · exact Or.inl h
      · have hh := ia q h
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hh
        rcases hh with rfl|rfl <;> contradiction
    · rcases h with h|⟨h,hn'⟩
      · exact Or.inl h
      · have hh := ic q h
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hh
        rcases hh with rfl|rfl <;> contradiction
  | all A ia =>
    intro q h
    simp only [Proof.identity,Proof.sequent,Formula.neg,List.mem_cons,List.mem_map,
      Sequent.mem_remove,Formula.shiftParams_at_var,List.mem_nil_iff,or_false] at h ⊢
    rcases h with h|⟨r,⟨h,hr⟩,rfl⟩
    · exact Or.inl h
    · rcases h with rfl|⟨h,hn⟩
      · exact Or.inr (by simp [Formula.rename,Formula.shiftParams_drop])
      · have hh := ia r h
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hh
        rcases hh with rfl|rfl <;> contradiction
  | ex A ia =>
    intro q h
    simp only [Proof.identity,Proof.sequent,Formula.neg,List.mem_cons,List.mem_map,
      Sequent.mem_remove,Formula.shiftParams_at_var,List.mem_nil_iff,or_false] at h ⊢
    rcases h with h|⟨r,⟨h,hr⟩,rfl⟩
    · exact Or.inr h
    · rcases h with rfl|⟨h,hn⟩
      · exact Or.inl (by simp [Formula.rename,Formula.shiftParams_drop])
      · have hh := ia r h
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hh
        rcases hh with rfl|rfl <;> contradiction

theorem Proof.inductionSequent (B : Bank) (F : Formula) (n : Nat) :
    ((Proof.inductionProof F n).sequent B).Sub
      [(F.at (.num 0)).neg,F.inductionFailure,F.at (.num n)] := by
  induction n with
  | zero =>
    intro p hp
    have h := identitySequent B (F.at (.num 0)) p hp
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h ⊢
    rcases h with rfl|rfl <;> simp
  | succ n ih =>
    intro p hp
    simp only [Proof.inductionProof,Proof.sequent,Formula.inductionFailure,List.mem_cons,
      List.mem_append,Sequent.mem_remove,List.mem_nil_iff,or_false] at hp
    have eq : (Formula.conj F (F.shiftParams.at (.succ (.var 0))).neg).at (.num n)=
        .conj (F.at (.num n)) (F.at (.num (n+1))).neg := by
      simp only [Formula.at,Formula.subst,Formula.neg_subst]
      congr 1
      exact congrArg Formula.neg (Formula.inductionStepInstance F n)
    rw [eq] at hp
    simp only [List.mem_cons,List.mem_nil_iff,or_false]
    rcases hp with hp|⟨hp,hn⟩
    · exact Or.inr (Or.inl hp)
    · rcases hp with hp|⟨hp,hn'⟩|⟨hp,hn'⟩
      · contradiction
      · have hh := ih p hp
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hh
        rcases hh with hp|hp|hp
        · exact Or.inl hp
        · exact Or.inr (Or.inl hp)
        · contradiction
      · have hh := identitySequent B (F.at (.num (n+1))) p hp
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hh
        rcases hh with hp|hp
        · exact Or.inr (Or.inr hp)
        · contradiction

#print axioms Proof.identitySequent
#print axioms Proof.inductionSequent

end ParameterFreeReaders.Buchholz.ID
