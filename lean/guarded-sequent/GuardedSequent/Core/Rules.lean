import GuardedSequent.Core.Syntax
/-! Finitary target and auxiliary cofinite interpretation. The two differ
only at a negative universal. `CF` has one fresh instance there, not a family
indexed by natural numbers. -/
namespace RichGentzen

inductive Signed where
  | pos (a : E)
  | neg (a : E)
  deriving DecidableEq, Repr

open Signed
abbrev Br := List Signed

def bound : Br → Nat
  | [] => 0
  | .pos a :: C | .neg a :: C => max a.roof (bound C)

abbrev Gnd (k : Nat) (x : E) := OK k [] x (.obj 0)

inductive NumEq (k : Nat) (C : Br) : E → E → Prop where
  | hyp {x y} : pos (.eq x y) ∈ C → NumEq k C x y
  | refl {x} : Gnd k x → NumEq k C x x
  | sym {x y} : NumEq k C x y → NumEq k C y x
  | trans {x y z} : NumEq k C x y → NumEq k C y z → NumEq k C x z
  | succ {x y} : NumEq k C x y → NumEq k C (.succ x) (.succ y)
  | add {x y a b} : NumEq k C x a → NumEq k C y b → NumEq k C (.add x y) (.add a b)
  | mul {x y a b} : NumEq k C x a → NumEq k C y b → NumEq k C (.mul x y) (.mul a b)
  | inj {x y} : NumEq k C (.succ x) (.succ y) → NumEq k C x y
  | addZ {x} : Gnd k x → NumEq k C (.add x .zero) x
  | addS {x y} : Gnd k x → Gnd k y → NumEq k C (.add x (.succ y)) (.succ (.add x y))
  | mulZ {x} : Gnd k x → NumEq k C (.mul x .zero) .zero
  | mulS {x y} : Gnd k x → Gnd k y → NumEq k C (.mul x (.succ y)) (.add (.mul x y) x)

/-- The indexed family has two presentations. `false` is literal finite
syntax, `true` permits cofinite binding for use in the metaproof. -/
inductive Proves (k : Nat) : Bool → Br → Prop where
  | bot {f C} : pos .bot ∈ C → Proves k f C
  | clash {f C x y} : pos (.ap x y) ∈ C → neg (.ap x y) ∈ C → Proves k f C
  | clashE {f C x y} : NumEq k C x y → neg (.eq x y) ∈ C → Proves k f C
  | impossible {f C x} : NumEq k C (.succ x) .zero → Proves k f C
  | notT {f C a} : pos (.neg a) ∈ C → Proves k f (neg a :: C) → Proves k f C
  | notF {f C a} : neg (.neg a) ∈ C → Proves k f (pos a :: C) → Proves k f C
  | andT {f C a b} : pos (.conj a b) ∈ C →
      Proves k f (pos a :: pos b :: C) → Proves k f C
  | andF {f C a b} : neg (.conj a b) ∈ C →
      Proves k f (neg a :: C) → Proves k f (neg b :: C) → Proves k f C
  | allT {f C s a t} : pos (.all s a) ∈ C → OK k [] t (.obj s) →
      Proves k f (pos (E.plug t 0 a) :: C) → Proves k f C
  | fresh {C s a n} : neg (.all s a) ∈ C → bound C ≤ n →
      Proves k false (neg (E.plug (.p s n) 0 a) :: C) → Proves k false C
  | cof {C s a n} : neg (.all s a) ∈ C → bound C ≤ n →
      (∀ i, n ≤ i → Proves k true (neg (E.plug (.p s i) 0 a) :: C)) → Proves k true C
  | betaT {f C s a t} : pos (.ap (.abs s a) t) ∈ C →
      Proves k f (pos (E.plug t 0 a) :: C) → Proves k f C
  | betaF {f C s a t} : neg (.ap (.abs s a) t) ∈ C →
      Proves k f (neg (E.plug t 0 a) :: C) → Proves k f C

abbrev CF (k : Nat) := Proves k false
abbrev Cof (k : Nat) := Proves k true

variable {k : Nat} {C D : Br} {x y : E}

theorem Proves.finite {f} (p : Proves k f C) : CF k C := by
  induction p with
  | bot h => exact .bot h
  | clash h j => exact .clash h j
  | clashE h j => exact .clashE h j
  | impossible h => exact .impossible h
  | notT h _ ih => exact .notT h ih
  | notF h _ ih => exact .notF h ih
  | andT h _ ih => exact .andT h ih
  | andF h _ _ ih jh => exact .andF h ih jh
  | allT h v _ ih => exact .allT h v ih
  | fresh h v _ ih => exact .fresh h v ih
  | cof h v _ ih => exact .fresh h v (ih _ (Nat.le_refl _))
  | betaT h _ ih => exact .betaT h ih
  | betaF h _ ih => exact .betaF h ih

theorem NumEq.change (p : NumEq k C x y)
    (e : ∀ u v, pos (.eq u v) ∈ C → NumEq k D u v) : NumEq k D x y := by
  induction p with
  | hyp h => exact e _ _ h
  | refl h => exact .refl h
  | sym _ ih => exact .sym ih
  | trans _ _ ih jh => exact .trans ih jh
  | succ _ ih => exact .succ ih
  | add _ _ ih jh => exact .add ih jh
  | mul _ _ ih jh => exact .mul ih jh
  | inj _ ih => exact .inj ih
  | addZ h => exact .addZ h
  | addS h j => exact .addS h j
  | mulZ h => exact .mulZ h
  | mulS h j => exact .mulS h j

theorem NumEq.mono (p : NumEq k C x y) (h : C ⊆ D) : NumEq k D x y :=
  p.change (fun _ _ m => .hyp (h m))

theorem Proves.weaker {f} (p : Proves k f C) (u : f = true) (h : C ⊆ D) : Cof k D := by
  induction p generalizing D with
  | bot a => exact .bot (h a)
  | clash a b => exact .clash (h a) (h b)
  | clashE a b => exact .clashE (a.mono h) (h b)
  | impossible a => exact .impossible (a.mono h)
  | notT a _ ih => exact .notT (h a) (ih u (List.cons_subset_cons _ h))
  | notF a _ ih => exact .notF (h a) (ih u (List.cons_subset_cons _ h))
  | andT a _ ih => exact .andT (h a) (ih u (List.cons_subset_cons _ (List.cons_subset_cons _ h)))
  | andF a _ _ ih jh => exact .andF (h a) (ih u (List.cons_subset_cons _ h)) (jh u (List.cons_subset_cons _ h))
  | allT a v _ ih => exact .allT (h a) v (ih u (List.cons_subset_cons _ h))
  | fresh => contradiction
  | @cof C s a n m _ _ ih =>
    exact .cof (h m) (Nat.le_max_left _ n) (fun i hi => ih i (by omega) u (List.cons_subset_cons _ h))
  | betaT a _ ih => exact .betaT (h a) (ih u (List.cons_subset_cons _ h))
  | betaF a _ ih => exact .betaF (h a) (ih u (List.cons_subset_cons _ h))

theorem Proves.mono (p : Cof k C) (h : C ⊆ D) : Cof k D := p.weaker rfl h

end RichGentzen
