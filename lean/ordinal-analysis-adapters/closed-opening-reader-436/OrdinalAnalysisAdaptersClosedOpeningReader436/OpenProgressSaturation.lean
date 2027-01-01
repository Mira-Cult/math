import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressConsistency
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID
namespace UniformHenkin
variable {V : Type} {B : Bank} {truth : V→Nat→List Nat→Bool}
noncomputable section
open Classical

def withWitness (Γ : Sequent) (A : Formula) : Sequent :=
  match A with
  | .ex F => F.at (.var (freshName (A::Γ)))::A::Γ
  | _ => A::Γ

theorem withWitnessSub (Γ : Sequent) (A : Formula) : Sequent.Sub (A::Γ) (withWitness Γ A) := by
  cases A <;> simp only [withWitness] <;> intro p h <;> simp_all

theorem withWitnessCons (v : V) (hB : B.scoped) (Γ : Sequent) (A : Formula)
    (h : Cons B truth (A::Γ)) : Cons B truth (withWitness Γ A) := by
  cases A with
  | ex F =>
    exact consWitness v hB F h (by simp) (freshName (.ex F::Γ))
      (fun p hp=>freshNameFresh _ p hp)
  | _ => exact h

def extend (B : Bank) (truth : V→Nat→List Nat→Bool) (Γ : Sequent) (A : Formula) : Sequent :=
  if Cons B truth (A::Γ) then withWitness Γ A else withWitness Γ A.neg

theorem extendCons (v : V) (hB : B.scoped) {Γ : Sequent} (h : Cons B truth Γ) (A : Formula) :
    Cons B truth (extend B truth Γ A) := by
  unfold extend
  split
  · exact withWitnessCons v hB Γ A ‹_›
  · exact withWitnessCons v hB Γ A.neg (consNeg h A ‹_›)

theorem extendSub (Γ : Sequent) (A : Formula) : Γ.Sub (extend B truth Γ A) := by
  unfold extend
  split <;> exact fun p hp=>withWitnessSub _ _ p (List.mem_cons.mpr (.inr hp))

theorem extendDecide (Γ : Sequent) (A : Formula) :
    A∈extend B truth Γ A ∨ A.neg∈extend B truth Γ A := by
  unfold extend
  split
  · exact .inl (withWitnessSub _ _ _ (by simp))
  · exact .inr (withWitnessSub _ _ _ (by simp))

theorem extendEx (Γ : Sequent) (A : Formula) (h : Cons B truth (Formula.ex A::Γ)) :
    ∃ i,A.at (.var i)∈extend B truth Γ (.ex A) := by
  unfold extend
  split
  · exact ⟨freshName (.ex A::Γ),by simp [withWitness]⟩
  · contradiction

structure Seed (B : Bank) (truth : V→Nat→List Nat→Bool) where
  context : Sequent
  consistent : Cons B truth context
  schedule : Nat→Formula
  cofinal : ∀ A n,∃ k,n≤k ∧ schedule k=A
  valuation : V
  bankScoped : B.scoped

namespace Seed
variable (s : Seed B truth)

def stage : Nat→Sequent
  | 0=>s.context
  | n+1=>extend B truth (stage n) (s.schedule n)

theorem stageCons (n : Nat) : Cons B truth (s.stage n) := by
  induction n with
  | zero => exact s.consistent
  | succ n ih => exact extendCons s.valuation s.bankScoped ih _

theorem stageNext (n : Nat) : (s.stage n).Sub (s.stage (n+1)) :=
  extendSub _ _

theorem stageInclude {n m : Nat} (h : n≤m) : (s.stage n).Sub (s.stage m) := by
  induction h with
  | refl=>exact Sequent.sub_refl _
  | step _ ih=>exact Sequent.sub_trans ih (s.stageNext _)

def Has (A : Formula) : Prop := ∃ n,A∈s.stage n

theorem hasDecide (A : Formula) : s.Has A ∨ s.Has A.neg := by
  obtain ⟨k,_,he⟩ := s.cofinal A 0
  rcases extendDecide (B:=B) (truth:=truth) (s.stage k) A with h|h
  · exact .inl ⟨k+1,by rw [stage,he];exact h⟩
  · exact .inr ⟨k+1,by rw [stage,he];exact h⟩

theorem hasClash {A : Formula} (a : s.Has A) (b : s.Has A.neg) : False := by
  obtain ⟨n,hn⟩:=a
  obtain ⟨m,hm⟩:=b
  let k:=max n m
  have a' := s.stageInclude (Nat.le_max_left n m) A hn
  have b' := s.stageInclude (Nat.le_max_right n m) A.neg hm
  apply s.stageCons k
  refine ⟨(UniformInitial.identity (B:=B) (truth:=truth) A).weaken ?_⟩
  intro p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with e|e
  · subst p; exact List.mem_map.mpr ⟨A.neg,b',Formula.neg_neg A⟩
  · subst p; exact List.mem_map.mpr ⟨A,a',rfl⟩

theorem hasNeg (A : Formula) : s.Has A.neg ↔ ¬s.Has A :=
  ⟨fun h ha=>s.hasClash ha h,fun h=>(s.hasDecide A).resolve_left h⟩

theorem hasFinite (Γ : Sequent) (h : ∀ p∈Γ,s.Has p) :
    ∃ n,Γ.Sub (s.stage n) := by
  induction Γ with
  | nil=>exact ⟨0,fun p hp=>by cases hp⟩
  | cons A Γ ih=>
    obtain ⟨n,hn⟩:=h A (by simp)
    obtain ⟨m,hm⟩:=ih (fun p hp=>h p (by simp [hp]))
    refine ⟨max n m,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with e|hp
    · subst p; exact s.stageInclude (Nat.le_max_left n m) A hn
    · exact s.stageInclude (Nat.le_max_right n m) p (hm p hp)

theorem hasNegatedSequent (Γ : Sequent) (d : UniformInitial B truth Γ)
    (h : ∀ p∈Γ,s.Has p.neg) : False := by
  obtain ⟨n,hn⟩:=s.hasFinite (Γ.map Formula.neg) (fun p hp=>by
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
    exact h q hq)
  apply s.stageCons n
  refine ⟨d.weaken ?_⟩
  intro p hp
  have he := hn p.neg (List.mem_map.mpr ⟨_,hp,rfl⟩)
  exact List.mem_map.mpr ⟨p.neg,he,Formula.neg_neg _⟩

theorem hasProof {A : Formula} (d : UniformInitial B truth [A]) : s.Has A := by
  rcases s.hasDecide A with h|h
  · exact h
  · exact False.elim (s.hasNegatedSequent [A] d (by
      intro p hp; obtain rfl:=List.mem_singleton.mp hp;exact h))

theorem hasEx {A : Formula} (h : s.Has (.ex A)) :
    ∃ i,s.Has (A.at (.var i)) := by
  obtain ⟨n,hn⟩:=h
  obtain ⟨k,nk,he⟩:=s.cofinal (.ex A) n
  have hcons : Cons B truth (.ex A::s.stage k) := by
    apply consSub (s.stageCons k)
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact s.stageInclude nk _ hn
    · exact hp
  obtain ⟨i,hi⟩:=extendEx (s.stage k) A hcons
  exact ⟨i,k+1,by rw [stage,he];exact hi⟩

#print axioms hasNegatedSequent
#print axioms hasEx
end Seed
end
end UniformHenkin
end ParameterFreeReaders.Buchholz.ID
