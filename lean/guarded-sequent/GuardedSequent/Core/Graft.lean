import GuardedSequent.Core.Rules
/-! Atomic equation graft, without a target rule for use of a theory axiom. -/
namespace RichGentzen
open Signed
variable {k : Nat} {C D R : Br} {x y u v : E} {s m : Signed}

theorem bury (h : C ⊆ m :: D) : s :: C ⊆ m :: s :: D := by
  intro a p
  rcases List.mem_cons.mp p with rfl|b
  · simp
  · rcases List.mem_cons.mp (h b) with rfl|c <;> simp_all only [List.mem_cons, true_or, or_true]

theorem unmarked (h : C ⊆ m::D) (p : s ∈ C) (g : s ≠ m) : s ∈ D :=
  (List.mem_cons.mp (h p)).resolve_left g

theorem NumEq.realize (p : NumEq k C x y) (h : C ⊆ neg (.eq u v)::D) :
    NumEq k D x y := p.change (fun _ _ a => .hyp (unmarked h a (by nofun)))

def Graft (k : Nat) (x y : E) (D : Br) := ∀ R : Br, D ⊆ R → NumEq k R x y → Cof k R

theorem Graft.tail (g : Graft k x y D) : Graft k x y (s::D) :=
  fun R u => g R (List.Subset.trans (List.subset_cons_of_subset _ (List.Subset.refl _)) u)

theorem Proves.graft_aux {f} (p : Proves k f C) (u : f = true)
    (h : C ⊆ neg (.eq x y) :: D) (g : Graft k x y D) : Cof k D := by
  induction p generalizing D with
  | bot a => exact .bot (unmarked h a (by nofun))
  | clash a b => exact .clash (unmarked h a (by nofun)) (unmarked h b (by simp))
  | clashE a b =>
    rcases List.mem_cons.mp (h b) with he|hb
    · cases he; exact g _ (List.Subset.refl _) (a.realize h)
    · exact .clashE (a.realize h) hb
  | impossible a => exact .impossible (a.realize h)
  | notT a _ ih => exact .notT (unmarked h a (by nofun)) (ih u (bury h) g.tail)
  | notF a _ ih => exact .notF (unmarked h a (by simp)) (ih u (bury h) g.tail)
  | andT a _ ih => exact .andT (unmarked h a (by nofun)) (ih u (bury (bury h)) g.tail.tail)
  | andF a _ _ ih jh =>
    exact .andF (unmarked h a (by simp)) (ih u (bury h) g.tail) (jh u (bury h) g.tail)
  | allT a v _ ih => exact .allT (unmarked h a (by nofun)) v (ih u (bury h) g.tail)
  | fresh => contradiction
  | @cof C s a n m _ _ ih =>
    exact .cof (unmarked h m (by simp)) (Nat.le_max_left _ n)
      (fun i hi => ih i (by omega) u (bury h) g.tail)
  | betaT a _ ih => exact .betaT (unmarked h a (by nofun)) (ih u (bury h) g.tail)
  | betaF a _ ih => exact .betaF (unmarked h a (by simp)) (ih u (bury h) g.tail)

theorem Proves.graft (p : Cof k (neg (.eq x y)::C)) (h : C ⊆ D) (g : Graft k x y D) :
    Cof k D := p.graft_aux rfl (List.cons_subset_cons _ h) g

/-- Equality evidence in the canonical phase structure. -/
def HasEq (k : Nat) (C : Br) (x y : E) : Prop := Cof k (neg (.eq x y) :: C)

namespace HasEq
theorem mono (h : HasEq k C x y) (g : C ⊆ D) : HasEq k D x y :=
  Proves.mono h (List.cons_subset_cons _ g)

theorem here (p : NumEq k C x y) : HasEq k C x y :=
  .clashE (p.mono (List.subset_cons_of_subset _ (List.Subset.refl _))) (by simp)

theorem one (p : HasEq k C x y)
    (f : ∀ R, NumEq k R x y → NumEq k R u v) : HasEq k C u v := by
  apply Proves.graft p (List.subset_cons_of_subset _ (List.Subset.refl _))
  exact fun R h g => .clashE (f R g) (h (by simp))

theorem two {s t} (p : HasEq k C x y) (q : HasEq k C s t)
    (f : ∀ R, NumEq k R x y → NumEq k R s t → NumEq k R u v) : HasEq k C u v := by
  apply Proves.graft p (List.subset_cons_of_subset _ (List.Subset.refl _))
  intro R h g
  apply Proves.graft q (List.Subset.trans (List.subset_cons_of_subset _ (List.Subset.refl _)) h)
  intro D d r
  exact .clashE (f D (g.mono d) r) (d (h (by simp)))

theorem absurd (p : HasEq k C (.succ x) .zero) : Cof k C := by
  apply Proves.graft p (List.Subset.refl _)
  exact fun _ _ g => .impossible g

theorem symm (p : HasEq k C x y) : HasEq k C y x := p.one (fun _ => .sym)
theorem trans (p : HasEq k C x y) (q : HasEq k C y u) : HasEq k C x u :=
  p.two q (fun _ => .trans)
theorem succ (p : HasEq k C x y) : HasEq k C (.succ x) (.succ y) := p.one (fun _ => .succ)
theorem inj (p : HasEq k C (.succ x) (.succ y)) : HasEq k C x y := p.one (fun _ => .inj)
theorem add (p : HasEq k C x y) (q : HasEq k C u v) : HasEq k C (.add x u) (.add y v) :=
  p.two q (fun _ => .add)
theorem mul (p : HasEq k C x y) (q : HasEq k C u v) : HasEq k C (.mul x u) (.mul y v) :=
  p.two q (fun _ => .mul)
end HasEq
end RichGentzen
