import CollapsingOrdinals.SingleBH
set_option autoImplicit false
namespace SingleBH.Config
open StagedBH
variable {Label : Type} (K : Config Label)

abbrev markerTerm (m : Label) : StagedBH.Term Label := .psi 0 m []

/-- An entire fresh weight occupied by a single support-free label.
A marker's uniqueness concerns only admitted trace labels. -/
structure Marker (n : Nat) where
  label : Label
  freshWeight : K.weight label = n+1
  admitted : ∀ g, n+1≤g → K.legal g label 0 = true
  self : ∀ cross, K.cmp label label cross = .eq
  only : ∀ g l arity, K.legal g l arity = true → K.weight l=n+1 → l=label ∧ arity=0

theorem markerValid {n : Nat} (M : Marker K n) (g : Nat) (hg : n+1≤g) :
    valid K g (markerTerm M.label)=true := by
  simp [valid,Term.stage,StagedBH.psiLegalEquation,spec,M.admitted _ hg,StagedBH.strictInc]

theorem markerNotBounded {n : Nat} (M : Marker K n) :
    ¬ bounded K n (markerTerm M.label) := by
  rw [boundedPsi,M.freshWeight]
  intro h
  omega

/-- Actual comparator: the support-free separator is strictly below
every valid nonprefix term other than the marker itself. -/
theorem markerFirst {n : Nat} (M : Marker K n) (g : Nat) (t : StagedBH.Term Label)
    (ht : valid K g t=true) (hn : ¬bounded K n t) :
    t=markerTerm M.label ∨ (compare K (markerTerm M.label) t=.lt ∧ compare K t (markerTerm M.label)=.gt) := by
  have aux : ∀ k (t : StagedBH.Term Label), t.size≤k→valid K g t=true→
      ¬bounded K n t→t=markerTerm M.label ∨ (compare K (markerTerm M.label) t=.lt ∧ compare K t (markerTerm M.label)=.gt) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro t htSize ht hn
      have st:=validStage K ht
      cases t with
      | omega s j => exact False.elim (hn (by trivial))
      | psi s l xs =>
        simp only [Term.stage] at st
        subst s
        by_cases he : ∃ x∈xs, ¬bounded K n x
        · obtain ⟨x,hx,hnb⟩:=he
          have hs:=Term.supportSmaller (.psi 0 l xs) x hx
          have hdec:=ih x.size (by omega) x (Nat.le_refl _) (validSupport K ht hx) hnb
          have yes : xs.any (fun x=>compare K (markerTerm M.label) x != .gt)=true := by
            rw [List.any_eq_true]
            refine ⟨x,hx,?_⟩
            rcases hdec with rfl|h
            · unfold compare
              rw [StagedBH.psiEquation]
              simp [spec,traceCmp,natCmp_same,M.self]
            · simp [h.1]
          right
          unfold compare at *
          constructor <;> rw [StagedBH.psiEquation] <;> simp [yes]
        · have hw : n<K.weight l := by
            apply Nat.lt_of_not_ge
            intro hn'
            apply hn
            rw [boundedPsi]
            exact ⟨hn',fun x hx=>Classical.byContradiction (fun h=>he ⟨x,hx,h⟩)⟩
          by_cases eq : K.weight l=n+1
          · have hl : K.legal g l xs.length=true := by
              simp only [valid,Term.stage,beq_self_eq_true,Bool.true_and] at ht
              rw [StagedBH.psiLegalEquation] at ht
              simp only [Bool.and_eq_true] at ht
              exact ht.1.1
            obtain ⟨rfl,hlen⟩:=M.only _ _ _ hl eq
            have : xs=[]:=List.length_eq_zero_iff.mp hlen
            subst xs
            exact .inl rfl
          · have hw' : K.weight M.label<K.weight l := by rw [M.freshWeight];omega
            right
            unfold compare
            constructor <;> rw [StagedBH.psiEquation] <;> simp [spec,traceCmp,natCmp_lt hw',natCmp_gt hw'] <;> split <;> simp
  exact aux t.size t (Nat.le_refl _) ht hn
theorem markerPredecessor {n : Nat} (M : Marker K n) (g : Nat)
    (t : StagedBH.Term Label) (h : valid K g t=true) (hg : n+1≤g) :
    compare K t (markerTerm M.label)=.lt ↔ bounded K n t := by
  constructor
  · intro cmp
    apply Classical.byContradiction
    intro hn
    rcases markerFirst K M g t h hn with e|e
    · subst t
      unfold compare at cmp
      rw [StagedBH.psiEquation] at cmp
      simp [spec,traceCmp,natCmp_same,M.self] at cmp
    · rw [e.2] at cmp
      contradiction
  · intro ht
    exact (cutoff K n t (markerTerm M.label) g g h (markerValid K M g hg) ht (markerNotBounded K M)).1

#print axioms markerFirst
#print axioms markerPredecessor
end SingleBH.Config
