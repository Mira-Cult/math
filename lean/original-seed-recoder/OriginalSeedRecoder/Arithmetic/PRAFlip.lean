import OriginalSeedRecoder.Arithmetic.PRAAtoms

/-!
Success at a physical link is a partial bijection. This uses the actual
pinned flag test, plus and truncated subtraction. No ambient renaming or
typing hypothesis is needed, nor a restriction on the direction code.
-/
namespace Aperture.PRA.Exec
variable {M : Type} [Ops M] [Model M] {m r c i j k : M}

theorem linkPinned (p : i <ₚ F m) (a : linkAt r c m i = S j) :
    i = j ∧ ∀ v, linkAt v c m i = S j := by
  simp only [linkAt,small p] at a ⊢
  refine ⟨?_,fun _ => a⟩
  by_cases f : getAt (G (G m)) i = Z
  · rw [f,condZ] at a;exact Equations.inj _ _ a
  rw [condNZ f] at a
  by_cases e : getAt (G (G m)) i = S c
  · rw [eqvHit _ _ e] at a;exact Equations.inj _ _ a
  rw [eqvMiss _ _ e] at a;exact False.elim (Equations.nz _ a.symm)

theorem linkAtFlip (a : linkAt r c m i = S j) :
    linkAt (flip r) c m j = S i := by
  rcases leOrLt (F m) i with p|p
  · simp only [linkAt,large p] at a
    by_cases e : r = Z
    · rw [e,condZ] at a
      have h := Equations.inj _ _ a
      rw [← h,e,flip,condZ]
      have b := leAddRight p (F (G m))
      simp only [linkAt,large (leTrans p (leParts _ _)),O,condS,large b,cancelRight]
    · rw [condNZ e] at a
      rcases leOrLt (F m ⊕ₚ F (G m)) i with b|b
      · rw [large b] at a
        have h := Equations.inj _ _ a
        have ip : F (G m) ≤ₚ i := leTrans (leParts' _ _) b
        have base : F m ≤ₚ i ⊖ₚ F (G m) := by
          have f := invSub _ _ b
          rw [addAssoc,addComm (F (G m)),← addAssoc] at f
          conv => rhs;lhs;rw [← f]
          rw [cancelRight];exact leParts _ _
        rw [← h,flip,condNZ e]
        simp only [linkAt,large base,condZ]
        rw [addComm,invSub _ _ ip]
      · rw [small b] at a;exact False.elim (Equations.nz _ a.symm)
  · obtain ⟨e,h⟩ := linkPinned p a
    subst j;exact h _

theorem Linked.flip (a : Linked m r c i j) : Linked m (Exec.flip r) c j i :=
  ⟨linkAtFlip a.1,a.2.imp_right linkAtFlip⟩

theorem Linked.leftUnique (a : Linked m r c i j) (b : Linked m r c k j) : i = k :=
  Equations.inj _ _ (a.flip.1.symm.trans b.flip.1)

theorem Linked.rightUnique (a : Linked m r c i j) (b : Linked m r c i k) : j = k :=
  Equations.inj _ _ (a.1.symm.trans b.1)

#print axioms Linked.flip
#print axioms Linked.leftUnique
end Aperture.PRA.Exec
