import PRALogic.Saturation

/-!
The quotient of open terms by provable equality along the consistent
saturation. The interpretation is only used to prove completeness; no
numerical certificate or comparator depends on quotient representatives.
-/
namespace Aperture.PRA.Object.Stage
open Bridge
variable {A : Theory} (s : Stage A)

def relation : Setoid Tm where
  r t u := s.Has (.eq t u)
  iseqv := ⟨s.refl,fun e => s.symm e,fun h e => s.trans h e⟩

def World := Quotient s.relation
def mark (t : Tm) : s.World := Quotient.mk s.relation t

theorem marked (a : s.World) : ∃ t, s.mark t = a := Quotient.exists_rep a

theorem markEq (t u : Tm) : s.mark t = s.mark u ↔ s.Has (.eq t u) :=
  ⟨Quotient.exact,@Quotient.sound Tm s.relation t u⟩

noncomputable def repr (a : s.World) : Tm := Classical.choose (s.marked a)

theorem markRepr (a : s.World) : s.mark (s.repr a) = a := Classical.choose_spec (s.marked a)

noncomputable instance ops : Ops s.World where
  eval f v := s.mark (.op f (fun j => s.repr (v j)))

variable {k : Nat}
def liftVec (v : Fin k → Tm) : Fin k → s.World := fun i => s.mark (v i)

theorem vecSurj (v : Fin k → s.World) : ∃ w, s.liftVec w = v :=
  ⟨fun i => s.repr (v i),funext fun i => s.markRepr (v i)⟩

theorem vecPush (t : Tm) (v : Fin k → Tm) :
    s.liftVec (push t v) = push (s.mark t) (s.liftVec v) := by
  funext i; exact Fin.cases rfl (fun _ => rfl) i

theorem vecNil : s.liftVec (k:=0) Fin.elim0 = Fin.elim0 :=
  funext fun i => Fin.elim0 i

theorem markOp (f : PR k) (v : Fin k → Tm) :
    s.mark (.op f v) = eval f (s.liftVec v) := by
  apply (s.markEq _ _).mpr
  apply s.congruence
  intro i
  exact (s.markEq _ _).mp (s.markRepr (s.mark (v i))).symm

theorem markZero : s.mark .zero = Z := by rw [Tm.zero,markOp,vecNil]; rfl

theorem markSucc (t : Tm) : s.mark t.succ = S (s.mark t) := by
  rw [Tm.succ,Tm.one,markOp,vecPush,vecNil]; rfl

def names (i : Nat) : s.World := s.mark (.var i)

theorem value (t : Tm) : t.val s.names = s.mark t := by
  induction t with
  | var i => rfl
  | op f v ih =>
    rw [Tm.val,markOp]; exact congrArg (eval f) (funext ih)

theorem truth (p : Fm) : p.holds s.names ↔ s.Has p := by
  induction p with
  | eq t u => rw [Fm.holds,s.value,s.value,s.markEq]
  | bot => exact ⟨False.elim,s.noBot⟩
  | imp p q ih jh => rw [Fm.holds,ih,jh,s.imp]

instance equations : Equations s.World where
  nz x := by
    obtain ⟨t,rfl⟩ := s.marked x
    rw [← s.markSucc,← s.markZero]
    intro h
    exact s.clash ⟨0,.nz t⟩ ((s.markEq _ _).mp h)
  inj x y := by
    obtain ⟨t,rfl⟩ := s.marked x
    obtain ⟨u,rfl⟩ := s.marked y
    rw [← s.markSucc,← s.markSucc,markEq,markEq]
    rintro ⟨n,d⟩
    exact ⟨n,.inj d⟩
  zero v := by
    obtain ⟨w,rfl⟩ := s.vecSurj v
    rw [← markOp,← markZero,markEq]
    exact ⟨0,.zero _⟩
  proj i v := by
    obtain ⟨w,rfl⟩ := s.vecSurj v
    rw [← markOp]
    exact (s.markEq _ _).mpr ⟨0,.proj i w⟩
  comp f g v := by
    obtain ⟨w,rfl⟩ := s.vecSurj v
    have h := (s.markEq _ _).mpr ⟨0,.comp f g w⟩
    rw [markOp,markOp] at h
    rw [h]
    exact congrArg (eval f) (funext fun i => s.markOp _ _)
  recZ b r v := by
    obtain ⟨w,rfl⟩ := s.vecSurj v
    rw [← markZero,← vecPush,← markOp,← markOp,markEq]
    exact ⟨0,.recZ b r w⟩
  recS b r t v := by
    obtain ⟨w,rfl⟩ := s.vecSurj v
    obtain ⟨x,rfl⟩ := s.marked t
    have h := (s.markEq _ _).mpr ⟨0,.recS b r x w⟩
    simp only [markOp,vecPush,markSucc] at h
    exact h

theorem satisfies : Satisfies s.World A := by
  intro p a ν
  have d : s.Has (p.sub (fun i => s.repr (ν i))) := ⟨0,.inst a _⟩
  have h := (s.truth _).mpr d
  simpa only [Fm.holdsSub,s.value,s.markRepr] using h

#print axioms equations
#print axioms satisfies
end Aperture.PRA.Object.Stage
