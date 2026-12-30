import OriginalSeedRecoder.Arithmetic.PRASelect

/-! Literal PR compilation of the finite cases in Select. -/
namespace Aperture.PRA
open Bridge

namespace Test
variable {k : Nat} {M : Type} [Ops M] [Model M]
def eq (x y : PR k) := Code.eqIf x y (Code.constant 1) .zero
def both (p q : PR k) := Code.eqIf p (Code.constant 1) q .zero
def either (p q : PR k) := Code.eqIf p (Code.constant 1) (Code.constant 1) q
theorem eqIff (s : Fin k → M) (x y : PR k) : eval (eq x y) s = O ↔ eval x s = eval y s := by
  rw [eq,Exec.eqvE,constE,Equations.zero,Pool.guardIff];exact and_iff_left rfl
theorem bothIff (s : Fin k → M) (x y : PR k) :
    eval (both x y) s = O ↔ eval x s = O ∧ eval y s = O := by
  rw [both,Exec.eqvE,constE,Equations.zero,Pool.guardIff];rfl
theorem eitherIff (s : Fin k → M) (x y : PR k) :
    eval (either x y) s = O ↔ eval x s = O ∨ eval y s = O := by
  rw [either,Exec.eqvE,constE]
  change Exec.eqv (eval x s) O O (eval y s) = O ↔ _
  by_cases e : eval x s = O
  · rw [Exec.eqvHit _ _ e];exact iff_of_true rfl (.inl e)
  · rw [Exec.eqvMiss _ _ e];exact ⟨Or.inr,fun a => a.resolve_left e⟩
end Test

namespace Exec.Select
open Test
variable {k : Nat} {M : Type} [Ops M] [Model M] {d n p q ins : M}

def matrix (d n p q ins : M) :=
  let a := G (G p)
  let u := F a
  let v := G a
  let h := P q
  (p = ticket q 0 a ∧ ins = Action.pick (clip a n)) ∨
  (q = S h ∧ (
    (p = ticket (S h) 1 a ∧ F a = h ∧ ins = Action.bind a h) ∨
    (p = ticket (S h) 2 (pairN u v) ∧ F u = h ∧ F v = h ∧ ins = Action.feed u h v h) ∨
    (p = ticket (S h) 3 (pairN u v) ∧ F u = h ∧ F v = d ∧ ins = Action.seal u h v d) ∨
    (p = ticket (S h) 4 a ∧ F a = h ∧ ins = Action.replay a h)))

theorem matrixIff : matrix d n p q ins ↔ Select d n p q ins := by
  constructor
  · intro e
    generalize a : G (G p) = z
    unfold matrix at e
    dsimp only at e;rw [a] at e
    generalize b : P q = j at e
    rcases e with ⟨rfl,rfl⟩|⟨rfl,⟨rfl,r,rfl⟩|⟨rfl,r,s,rfl⟩|⟨rfl,r,s,rfl⟩|⟨rfl,r,rfl⟩⟩
    · exact .pick _ _
    · exact .bind r
    · exact .feed r s
    · exact .seal r s
    · exact .replay r
  · intro e
    cases e with
    | pick i q =>
      left; simp only [ticket,sndPair,and_self]
    | bind r =>
      right; refine ⟨by rw [predS],.inl ?_⟩
      simp only [ticket,sndPair,predS,r,and_self]
    | feed r s =>
      right; refine ⟨by rw [predS],.inr (.inl ?_)⟩
      simp only [ticket,sndPair,fstPair,predS,r,s,and_self]
    | «seal» r s =>
      right; refine ⟨by rw [predS],.inr (.inr (.inl ?_))⟩
      simp only [ticket,sndPair,fstPair,predS,r,s,and_self]
    | replay r =>
      right; refine ⟨by rw [predS],.inr (.inr (.inr ?_))⟩
      simp only [ticket,sndPair,predS,r,and_self]

open Code (one first second pair inc constant pred ltIf)
def test (d n p q ins : PR k) : PR k :=
  let a := one Code.second (one Code.second p)
  let u := one first a
  let v := one Code.second a
  let h := one pred q
  let bound := one pred n
  let idx := ltIf a bound a bound
  let node (j : Nat) (x : PR k) := pair (constant j) x
  let t (j : Nat) (x : PR k) := pair (inc h) (node j x)
  either
    (both (eq p (pair q (node 0 a))) (eq ins (node 0 idx)))
    (both (eq q (inc h)) (either
      (both (eq p (t 1 a)) (both (eq (one first a) h) (eq ins (node 1 (pair a h))))) (either
      (both (eq p (t 2 (pair u v))) (both (eq (one first u) h) (both (eq (one first v) h)
        (eq ins (node 2 (pair (pair u h) (pair v h))))))) (either
      (both (eq p (t 3 (pair u v))) (both (eq (one first u) h) (both (eq (one first v) d)
        (eq ins (node 3 (pair (pair u h) (pair v d)))))))
      (both (eq p (t 4 a)) (both (eq (one first a) h) (eq ins (node 4 (pair a h)))))))))

theorem testIff (d n p q ins : PR k) (s : Fin k → M) :
    eval (test d n p q ins) s = O ↔
      Select (eval d s) (eval n s) (eval p s) (eval q s) (eval ins s) := by
  rw [← matrixIff]
  simp only [test,eitherIff,bothIff,eqIff,lessE,pra_eval]
  rfl

#print axioms testIff
end Exec.Select
end Aperture.PRA
