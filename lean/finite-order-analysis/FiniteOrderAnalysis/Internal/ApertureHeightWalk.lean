import FiniteOrderAnalysis.Internal.ApertureHeightCones

/-! From a local machine interpretation to the missing least-element
property. Only a one-step simulation of prefix extensions is requested.
The history starts at the bare launch, without a width header. -/
namespace Aperture.Names.Mixed.Height
open Z3Source Z3Source.Diagram
variable {vmax : Nat}

def Front (next : N → N → N → N → Prop) (U : N → N → Prop) :=
  ∀ x k, (∀ y l, next x k y l → U y l) → U x k

def Terminal (T : Cones) (w : N) := ∀ i v, ¬T.child w i v

-- A single run machine, without any rank or termination field.
-- The first duty is the semantics of the finitely many instructions
-- in Local, not an assumption about paths or histories.
structure Engine (M : Henkin (vmax+3)) (d : Nat) where
  ops : Ops vmax
  data : Data vmax
  next : N → N → N → N → Prop
  check : ∀ U, Binary M U → Front next U → Local M {ops with run := U} data d

structure Walk (M : Henkin (vmax+3)) (T : Cones) (d : Nat) extends Engine M d where
  atState : N → N → N → Prop -- prefix, result, stack
  describe : Triple M atState
  follow : ∀ w x k i v, atState w x k → T.child w i v →
    Terminal T v ∨ ∃ y l, next x k y l ∧ atState v y l

def Starts (M : Henkin (vmax+3)) (T : Cones) (d : Nat) (w : N) :=
  ∃ m : Walk M T d, m.atState w m.data.dot (m.ops.push .launch m.data.nil)

variable {M : Henkin (vmax+3)} {T : Cones} {P : N → Prop} {R : N → N → Prop}
  {d : Nat} {w : N}

def Free (m : Walk M T d) (R : N → N → Prop) (P : N → Prop) (x k : N) :=
  ∀ w, m.atState w x k → ¬Defect T R P w

theorem freeVisible (t : OrderLaws M T R) (p : Unary M P) (m : Walk M T d) :
    Binary M (Free m R P) := by
  intro Y a x k e z l
  exact Form.every (s := .nat) (F := fun w y => m.atState w (x y) (k y) → ¬Defect T R P w)
    numerals (.arr (m.describe (e.next _) (.fresh _ _) z.old l.old)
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

theorem noDefect (t : OrderLaws M T R) (p : Unary M P) (j : Starts M T d T.root) :
    ¬Descent R P := fun l => startFree t p j (rootDefect t p l)

end Aperture.Names.Mixed.Height
