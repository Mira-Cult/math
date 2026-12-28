import LaverEmbeddingPeriods.Checklist

/-! Simultaneous finite bounds and a unique least next ordinal.
No choice of a sequence of parameter witnesses. -/
set_option autoImplicit false
open LaverCopy.SetImage

namespace LaverCopy.Traces
universe u v
variable {V : Type u} {Index : Type v} {m : Rel V} {d : V → V → V}
    {D cap : V} {L o : Index → V} {i j : Index}

/-- Natural indexing of all proper levels. Only names (o), not the
layers themselves, have to form a bijection with ordinals below cap. -/
structure Full (m : Rel V) (cap : V) (o : Index → V) : Prop where
  covers : ∀ b, m b cap → ∃ i, o i=b
  unique : Function.Injective o

/-- Collection deliberately remains an individual-formula input. -/
def OneBound (m : Rel V) (D : V) (L : Index → V) :=
  ∀ i p, ∃ j, WitnessBound m D (L i) (L j) p

def Enough (m : Rel V) (D : V) (L o : Index → V)
    (i : Index) (l : List Form) (j : Index) :=
  m (o i) (o j) ∧ ∀ p, p ∈ l → WitnessBound m D (L i) (L j) p

theorem mono_level (W : Tower m d D cap L o) (rank : Ranked m D L o)
    (sub : SetImage.Sub m (o i) (o j)) : SetImage.Sub m (L i) (L j) := by
  obtain ⟨p,mono,ok⟩ := rank
  exact mono _ _ _ _ (W.low _ (W.level i)) (W.layer i)
    (W.low _ (W.level j)) (W.layer j) (ok i) (ok j) sub

theorem joint_ord (W : Tower m d D cap L o) (i j : Index) :
    ∃ k, SetImage.Sub m (o i) (o k) ∧ SetImage.Sub m (o j) (o k) := by
  rcases (W.ord.child (W.level i)).sub_or_lt (W.ord.child (W.level j)) W.wf W.ext with h|h
  · exact ⟨j,h,incl _⟩
  · exact ⟨i,incl _,(W.ord.child (W.level i)).1 _ h⟩

theorem finite_bounds (W : Tower m d D cap L o) (rank : Ranked m D L o)
    (collection : OneBound m D L) (i : Index) (l : List Form) :
    ∃ j, Enough m D L o i l j := by
  induction l with
  | nil =>
    obtain ⟨j,h⟩ := W.above _ (W.level i)
    exact ⟨j,h,by intro p hp; cases hp⟩
  | cons p l ih =>
    obtain ⟨a,ia,rest⟩ := ih
    obtain ⟨b,first⟩ := collection i p
    obtain ⟨j,aj,bj⟩ := joint_ord W a b
    refine ⟨j,aj _ ia,fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with eq|tail
    · rw [eq]
      exact first.weaken (mono_level W rank bj)
    · exact (rest q tail).weaken (mono_level W rank aj)

def LeastIndex (m : Rel V) (o : Index → V) (P : Index → Prop) (i : Index) :=
  P i ∧ ∀ j, P j → ¬ m (o j) (o i)

theorem min_level (wf : WellFounded m) (o : Index → V) {P : Index → Prop} (found : ∃ i, P i) :
    ∃ i, LeastIndex m o P i := by
  have search (a : V) (h : ∃ i, P i ∧ o i=a) : ∃ i, LeastIndex m o P i := by
    induction a using wf.induction with
    | h a ih =>
      obtain ⟨i,pi,eq⟩ := h
      by_cases sub : ∃ j, P j ∧ m (o j) a
      · obtain ⟨j,pj,ja⟩ := sub
        exact ih _ ja ⟨j,pj,rfl⟩
      · exact ⟨i,pi,fun j pj ji => sub ⟨j,pj,eq ▸ ji⟩⟩
  obtain ⟨i,h⟩ := found
  exact search _ ⟨i,h,rfl⟩

theorem LeastIndex.unique (W : Tower m d D cap L o) (full : Full m cap o)
    {P : Index → Prop} (fi : LeastIndex m o P i) (fj : LeastIndex m o P j) : i=j := by
  apply full.unique
  rcases (W.ord.2 _ (W.level i)).2 _ (W.level j) with h|h|h
  · exact h
  · exact False.elim (fj.2 _ fi.1 h)
  · exact False.elim (fi.2 _ fj.1 h)

def Run (m : Rel V) (D : V) (L o : Index → V) (start : Index) (f : Nat → Index) :=
  f 0=start ∧
  ∀ n, LeastIndex m o (Enough m D L o (f n) (checklist n)) (f (n+1))

theorem build_run (W : Tower m d D cap L o) (rank : Ranked m D L o)
    (collection : OneBound m D L) (i : Index) : ∃ f, Run m D L o i f := by
  have existsNext (k : Nat) (a : Index) :=
    min_level W.wf o (finite_bounds W rank collection a (checklist k))
  let f := fun n => Nat.rec (motive:=fun _ => Index) i
    (fun k a => Classical.choose (existsNext k a)) n
  exact ⟨f,rfl,fun n => Classical.choose_spec (existsNext n (f n))⟩

theorem Run.unique (W : Tower m d D cap L o) (full : Full m cap o)
    {f g : Nat → Index} (p : Run m D L o i f) (q : Run m D L o i g) : f=g := by
  funext n
  induction n with
  | zero => exact p.1.trans q.1.symm
  | succ n ih =>
    have left := p.2 n
    rw [ih] at left
    exact LeastIndex.unique W full left (q.2 n)

theorem Run.up {f : Nat → Index} (W : Tower m d D cap L o) (rank : Ranked m D L o)
    (run : Run m D L o i f) (n : Nat) : SetImage.Sub m (L (f n)) (L (f (n+1))) :=
  mono_level W rank ((W.ord.child (W.level _)).1 _ (run.2 n).1.1)

theorem Run.exhausts {f : Nat → Index} (run : Run m D L o i f) :
    Exhausts m D (fun n => L (f n)) :=
  fun n => (run.2 n).1.2

#print axioms finite_bounds
#print axioms build_run
#print axioms Run.unique
#print axioms Run.exhausts

end LaverCopy.Traces
