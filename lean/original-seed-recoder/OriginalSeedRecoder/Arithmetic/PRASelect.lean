import OriginalSeedRecoder.Arithmetic.PRAMove

/-!
Static, width-sensitive selection of a build instruction. The instruction
records both the private child's syntax and its public height. Inspecting
the root suffices: neither child is reduced, even when the parent is a seal.
-/
namespace Aperture.PRA.Exec
open Bridge

variable {M : Type} [Ops M] [Model M] {d n p q u h v j w i ins : M}

namespace Action
def pick (i : M) := pairN (lit 0) i
def bind (u h : M) := pairN (lit 1) (pairN u h)
def feed (u h v j : M) := pairN (lit 2) (pairN (pairN u h) (pairN v j))
def «seal» (u h w d : M) := pairN (lit 3) (pairN (pairN u h) (pairN w d))
def replay (u h : M) := pairN (lit 4) (pairN u h)
end Action

def clip (a n : M) := less a (P n) a (P n)

inductive Select (d n : M) : M → M → M → Prop where
  | pick (i q : M) : Select d n (ticket q 0 i) q (Action.pick (clip i n))
  | bind {u h : M} (child : F u = h) :
      Select d n (ticket (S h) 1 u) (S h) (Action.bind u h)
  | feed {u v h : M} (left : F u = h) (right : F v = h) :
      Select d n (ticket (S h) 2 (pairN u v)) (S h) (Action.feed u h v h)
  | seal {u w h : M} (child : F u = h) (stencil : F w = d) :
      Select d n (ticket (S h) 3 (pairN u w)) (S h) (Action.seal u h w d)
  | replay {u h : M} (child : F u = h) :
      Select d n (ticket (S h) 4 u) (S h) (Action.replay u h)

theorem pairEq {a b c d : M} : pairN a b = pairN c d ↔ a = c ∧ b = d := by
  constructor
  · intro e;exact ⟨by rw [← fstPair a b,e,fstPair],by rw [← sndPair a b,e,sndPair]⟩
  · rintro ⟨rfl,rfl⟩;rfl

theorem litEq {i j : Nat} : (lit i : M) = lit j ↔ i = j :=
  ⟨litInjective _ _,congrArg lit⟩

namespace Select
theorem height (e : Select d n p q ins) : F p = q := by cases e <;> rw [ticket,fstPair]

theorem bindInfo (e : Select d n p q (Action.bind u h)) :
    p = ticket (S h) 1 u ∧ q = S h ∧ F u = h := by
  generalize a : Action.bind u h = o at e
  cases e <;> simp (config := {decide := true}) only
    [Action.bind,Action.pick,Action.feed,Action.seal,Action.replay,pairEq,litEq,
      false_and,true_and] at a
  rcases a with ⟨rfl,rfl⟩;exact ⟨rfl,rfl,by assumption⟩

theorem feedInfo (e : Select d n p q (Action.feed u h v j)) :
    p = ticket (S h) 2 (pairN u v) ∧ q = S h ∧ F u = h ∧ F v = h ∧ j = h := by
  generalize a : Action.feed u h v j = o at e
  cases e <;> simp (config := {decide := true}) only
    [Action.bind,Action.pick,Action.feed,Action.seal,Action.replay,pairEq,litEq,
      false_and,true_and] at a
  rcases a with ⟨⟨rfl,rfl⟩,rfl,rfl⟩;exact ⟨rfl,rfl,by assumption,by assumption,rfl⟩

theorem sealInfo (e : Select d n p q (Action.seal u h w j)) :
    p = ticket (S h) 3 (pairN u w) ∧ q = S h ∧ F u = h ∧ F w = d ∧ j = d := by
  generalize a : Action.seal u h w j = o at e
  cases e <;> simp (config := {decide := true}) only
    [Action.bind,Action.pick,Action.feed,Action.seal,Action.replay,pairEq,litEq,
      false_and,true_and] at a
  rcases a with ⟨⟨rfl,rfl⟩,rfl,rfl⟩;exact ⟨rfl,rfl,by assumption,by assumption,rfl⟩

theorem replayInfo (e : Select d n p q (Action.replay u h)) :
    p = ticket (S h) 4 u ∧ q = S h ∧ F u = h := by
  generalize a : Action.replay u h = o at e
  cases e <;> simp (config := {decide := true}) only
    [Action.bind,Action.pick,Action.feed,Action.seal,Action.replay,pairEq,litEq,
      false_and,true_and] at a
  rcases a with ⟨rfl,rfl⟩;exact ⟨rfl,rfl,by assumption⟩

theorem pickInfo (e : Select d n p q (Action.pick i)) :
    p = ticket q 0 (G (G p)) ∧ i = clip (G (G p)) n := by
  generalize a : Action.pick i = o at e
  cases e <;> simp (config := {decide := true}) only
    [Action.bind,Action.pick,Action.feed,Action.seal,Action.replay,pairEq,litEq,
      false_and,true_and] at a
  simp only [ticket,sndPair,a,and_self]

omit [Model M] in
theorem changeWidth (e : Select d n p q ins) {m : M} (same : n = m) :
    Select d m p q ins := same ▸ e

end Select
end Aperture.PRA.Exec
