import FiniteOrderAnalysis.Internal.ApertureDiagramSequence

/-! The represented graph and the quantifiers in WO use just the
first two sorts. Proving the sentence may use more sorts. -/
namespace Aperture.Names
open Bridge Formula Z3Source Z3Source.Diagram

def Plane (x : Fm) := ∀ n r t, x.wf (n::r::t) = x.wf [n,r,0]

namespace Plane
variable {x y : Fm} {k : Nat}

theorem natural (z : NumTm) (n r : Nat) (t : Ctx) :
    z.wf (n::r::t) = z.wf [n,r,0] := by
  induction z with
  | var i => rfl
  | zero => rfl
  | succ _ h => exact h
  | add _ _ l g | mul _ _ l g => simp only [NumTm.wf,l,g]

theorem eq (a b : NumTm) : Plane (.eqN a b) := by
  intro n r t
  simp only [Fm.eqN,Fm.wf,Tm.has,Tm.wf,natural a n r t,natural b n r t]
  rfl

theorem mem (a : NumTm) (i : Nat) : Plane (.memN a i) := by
  intro n r t
  simp only [Fm.memN,Fm.wf,Tm.has,Tm.wf,natural a n r t]
  rfl

theorem pair (a b : NumTm) : Plane (graph a b) := mem _ _

theorem both (a : Plane x) (b : Plane y) : Plane (.and x y) :=
  fun n r t => by simp only [Fm.wf,a n r t,b n r t]

theorem arrow (a : Plane x) (b : Plane y) : Plane (.imp x y) :=
  fun n r t => by simp only [Fm.wf,a n r t,b n r t]

theorem every (a : Plane x) : Plane (.all .nat x) :=
  fun n r t => a (n+1) r t

theorem set (a : Plane x) : Plane (.all .real x) :=
  fun n r t => a n (r+1) t

theorem some (a : Plane x) : Plane (.ex .nat x) :=
  fun n r t => a (n+1) r t

theorem bundle (k : Nat) (a : Plane x) : Plane (exVec k x) := by
  induction k generalizing x with
  | zero => exact a
  | succ j h => exact h a.some

theorem join {f : Fin k → Fm} (a : ∀ i, Plane (f i)) : Plane (conjunction k f) := by
  induction k with
  | zero => intros n r t; rfl
  | succ j h => exact both (a 0) (h fun i => a i.succ)

theorem represented (p : PR k) (xs : Terms k) (y : NumTm) :
    Plane (represent p xs y) := by
  induction p generalizing y with
  | zero | succ | proj => exact eq _ _
  | @comp n m f gs hf hg =>
    rw [represent]
    exact bundle m (both (join fun i => hg i _ _) (hf _ _))
  | recN b f hb hf =>
    rw [represent]
    exact set (arrow (both (every (arrow (hb _ _) (pair _ _)))
      (every (every (every (arrow (both (pair _ _) (hf _ _)) (pair _ _)))))) (pair _ _))

theorem sentence (p : PR 2) : Plane (WO (formula p)) := by
  unfold WO
  exact set (arrow
    (both (every (some (pair _ _))) (every (every (every
      (arrow (both (pair _ _) (pair _ _)) (eq _ _))))))
    (some (some (some (both (pair _ _)
      (both (pair _ _) (show Plane (.neg (formula p)) from
        fun n r t => represented p _ _ n r t)))))))

end Plane

theorem twoOrMore {k : Nat} (p : PR 2) (g : 2 ≤ k) : (WO (formula p)).wf (Ctx.empty k) = true := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le g
  rw [Nat.add_comm]
  exact (Plane.sentence p 0 0 (List.replicate j 0)).trans (closedWO p)

end Aperture.Names

