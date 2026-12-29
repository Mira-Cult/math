import FiniteOrderAnalysis.Internal.ApertureDiagramCones

/-! From a local machine interpretation to the missing least-element
property. Only a one-step simulation of prefix extensions is requested.
Header descent is the ordinary finite induction for the successive
prefix joins Q; it never ranges over suspended program values. -/
namespace Aperture.Names.Mixed.Board
open Z3Source Z3Source.Diagram

def Front (next : N → N → N → N → Prop) (U : N → N → Prop) :=
  ∀ x k, (∀ y l, next x k y l → U y l) → U x k

def Terminal (T : Cones) (w : N) := ∀ i v, ¬T.child w i v

-- A single run machine, without any rank or termination field.
-- The first duty is the semantics of the finitely many instructions
-- in Local, not an assumption about paths or histories.
structure Engine (M : Henkin 3) (d : Nat) where
  ops : Ops
  data : Data
  next : N → N → N → N → Prop
  check : ∀ U, Binary M U → Front next U → Local M {ops with run := U} data d

structure Walk (M : Henkin 3) (T : Cones) (d : Nat) extends Engine M d where
  atState : N → N → N → Prop -- prefix, result, stack
  describe : Triple M atState
  follow : ∀ w x k i v, atState w x k → T.child w i v →
    Terminal T v ∨ ∃ y l, next x k y l ∧ atState v y l

def Starts (M : Henkin 3) (T : Cones) (d : Nat) (w : N) :=
  ∃ m : Walk M T d, m.atState w m.data.dot (m.ops.push .launch m.data.nil)

structure Join (M : Henkin 3) (T : Cones) (d : Nat) where
  header : Nat → N → Prop
  initial : header d T.root
  zero : ∀ w, header 0 w → Starts M T 0 w
  step : ∀ n, n < d → ∀ w i v, header (n+1) w → T.child w i v →
    (Equal M i .zero ∧ header n v) ∨ (¬Equal M i .zero ∧ Starts M T (n+1) v)

variable {M : Henkin 3} {T : Cones} {P : N → Prop} {R : N → N → Prop}
  {d : Nat} {w : N}

def Free (m : Walk M T d) (R : N → N → Prop) (P : N → Prop) (x k : N) :=
  ∀ w, m.atState w x k → ¬Defect T R P w

theorem freeVisible (t : OrderLaws M T R) (p : Unary M P) (m : Walk M T d) :
    Binary M (Free m R P) := by
  intro Y a x k e z l
  exact Form.every (s := .nat) (F := fun w y => m.atState w (x y) (k y) → ¬Defect T R P w)
    (by decide) (.arr (m.describe (e.next _) (.fresh _ _) z.old l.old)
      (defectVisible t p (e.next _) (.fresh _ _)).neg)

theorem freeFront (t : OrderLaws M T R) (p : Unary M P) (m : Walk M T d) :
    Front m.next (Free m R P) := by
  intro x k h w e
  apply coneStep t p
  intro i v a
  rcases m.follow w x k i v e a with y|⟨u,l,o,f⟩
  · exact coneStep t p (fun j z b => (y j z b).elim)
  · exact h _ _ o v f

theorem startFree (t : OrderLaws M T R) (p : Unary M P) (m : Starts M T d w) :
    ¬Defect T R P w := by
  obtain ⟨m,e⟩ := m
  have h := m.check _ (freeVisible t p m) (freeFront t p m)
  exact launch h m.data.nil w e

theorem noDefect (t : OrderLaws M T R) (p : Unary M P) (j : Join M T d) :
    ¬Descent R P := by
  have h (n : Nat) (q : n ≤ d) : ∀ w, j.header n w → ¬Defect T R P w := by
    induction n with
    | zero => exact fun _ e => startFree t p (j.zero _ e)
    | succ n ih =>
      intro w e
      apply coneStep t p
      intro i v f
      rcases j.step n q w i v e f with ⟨_,a⟩|⟨_,a⟩
      · exact ih (Nat.le_of_succ_le q) v a
      · exact startFree t p a
  exact fun l => h d (Nat.le_refl _) _ j.initial (rootDefect t p l)

end Aperture.Names.Mixed.Board
