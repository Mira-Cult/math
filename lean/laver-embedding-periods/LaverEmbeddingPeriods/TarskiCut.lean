import LaverEmbeddingPeriods.LeastRun

/-! Close a ranked tower under the unique increasing run of finite
bounds. One more ordinary hierarchy fact is explicit: resident subsets
of a lower level belong to any strictly higher level. -/
set_option autoImplicit false
open LaverCopy.SetImage

namespace LaverCopy.Traces
universe u v
variable {V : Type u} {Index : Type v} {m : Rel V} {d : V → V → V}
    {D cap : V} {L o : Index → V} {i j : Index} {f : Nat → Index}

def StepUp (m : Rel V) (D : V) (L o : Index → V) :=
  ∀ i j, m (o i) (o j) → ∀ x, m x D → SetImage.Sub m x (L i) → m x (L j)

/-- Boundedness supplies the union as a proper ordinal in the source.
The names of levels are externally indexed, not assumed to live in D. -/
theorem union_level (W : Tower m d D cap L o) (full : Full m cap o)
    (cf : CountablyBounded m cap) (f : Nat → Index) :
    ∃ j, ∀ x, m x (o j) ↔ ∃ n, m x (o (f n)) := by
  obtain ⟨C,t,_,code,tc,un⟩ := W.chain_set (f:=fun n => o (f n)) cf (fun n => W.level _)
  obtain ⟨j,eq⟩ := full.covers _ tc
  refine ⟨j,fun x => ?_⟩
  rw [eq,un]
  constructor
  · rintro ⟨y,yc,xy⟩
    obtain ⟨n,rfl⟩ := (code y).mp yc
    exact ⟨n,xy⟩
  · rintro ⟨n,xn⟩
    exact ⟨_,(code _).mpr ⟨n,rfl⟩,xn⟩

theorem union_ranks (W : Tower m d D cap L o) (rank : Ranked m D L o)
    (step : StepUp m D L o)
    (u : ∀ x, m x (o j) ↔ ∃ n, m x (o (f n))) :
    ∀ x, m x (L j) ↔ ∃ n, m x (L (f n)) := by
  intro x
  constructor
  · intro xj
    obtain ⟨k,kj,sub⟩ := W.lower j x xj
    obtain ⟨n,kn⟩ := (u _).mp kj
    exact ⟨n,step k _ kn x (W.inside xj) sub⟩
  · rintro ⟨n,xn⟩
    have sub : SetImage.Sub m (o (f n)) (o j) := fun y yn => (u _).mpr ⟨n,yn⟩
    exact mono_level W rank sub _ xn

theorem Run.gives_cut (W : Tower m d D cap L o) (rank : Ranked m D L o)
    (step : StepUp m D L o) (run : Run m D L o i f)
    (u : ∀ x, m x (o j) ↔ ∃ n, m x (o (f n))) :
    Elementary m (L j) D id := by
  exact union_elementary (U:=fun n => L (f n)) W.wf (W.trans _ (W.layer j))
    (run.up W rank) (union_ranks W rank step u) run.exhausts

theorem Run.limit (run : Run m D L o i f)
    (u : ∀ x, m x (o j) ↔ ∃ n, m x (o (f n))) :
    (∃ x, m x (o j)) ∧ ∀ x, m x (o j) → ∃ y, m y (o j) ∧ m x y := by
  have lt (n : Nat) : m (o (f n)) (o j) := (u _).mpr ⟨n+1,(run.2 n).1.1⟩
  refine ⟨⟨_,lt 0⟩,fun x xj => ?_⟩
  obtain ⟨n,xn⟩ := (u x).mp xj
  exact ⟨_,lt n,xn⟩

theorem cuts_from_collection (W : Tower m d D cap L o) (rank : Ranked m D L o)
    (full : Full m cap o) (step : StepUp m D L o)
    (cf : CountablyBounded m cap) (collection : OneBound m D L) :
    Cuts m D cap L o := by
  intro z b zD bc
  obtain ⟨iz,zi,_⟩ := W.joint z z zD zD
  obtain ⟨ib,bi⟩ := W.above b bc
  obtain ⟨i,zi',bi'⟩ := joint_ord W iz ib
  obtain ⟨f,run⟩ := build_run W rank collection i
  obtain ⟨j,union⟩ := union_level W full cf f
  have ij : SetImage.Sub m (o i) (o j) := by
    intro x xi
    exact (union _).mpr ⟨0,by rw [run.1]; exact xi⟩
  exact ⟨j,mono_level W rank (incl_trans zi' ij) _ zi,ij _ (bi' _ bi),
    run.gives_cut W rank step union⟩

#print axioms union_level
#print axioms union_ranks
#print axioms Run.limit
#print axioms Run.gives_cut
#print axioms cuts_from_collection

end LaverCopy.Traces
