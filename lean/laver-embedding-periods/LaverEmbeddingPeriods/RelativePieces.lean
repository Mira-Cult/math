import LaverEmbeddingPeriods.InverseRange

/-! Split the graph argument. Being bounded and being resident
are different tests; the first-order target sees only their
intersection. -/
set_option autoImplicit false
open LaverCopy.SetImage
namespace LaverCopy.Traces.Cumulative
universe u
variable {V : Type u} {m : Rel V} {d : V → V → V} {H : V → V}
  {a b c S T A B X Y Γ x y g M N : V} {F f p : V → V}

open Binary
universe v
variable {I : Type v} {L : I → V} {D : V}

theorem relative_piece (W : Layers m d T L)
    (real : Relative m M T N) (tr : Transitive m M) (pairs : Paired m d M)
    (nM : m N M) (dn : m D N) (td : Transitive m D) (tn : Transitive m N)
    (E : Elementary m D N F) (all : Images m M D) (ad : m A D) :
    ∃ g, m g N ∧ Graph m d A g F := by
  have dt := real.sub _ dn
  have dm := tr _ nM _ dn
  have maps (x : V) (xa : m x A) : m (F x) (F A) :=
    (E.member (td _ ad _ xa) ad).mp xa
  have raw (x : V) (xa : m x A) : m (pair d x (F x)) M :=
    pairs _ _ (tr _ dm _ (td _ ad _ xa))
      (tr _ nM _ (tn _ (E.1 _ ad) _ (maps x xa)))
  obtain ⟨g',gm,im⟩ := all A ad (fun x => pair d x (F x)) raw
  obtain ⟨q,qt,graph,clean⟩ := graph_code W (W.trans _ dt _ ad)
    (real.sub _ (E.1 _ ad)) maps
  have eq : g'=q := by
    apply W.ext
    intro z
    rw [im]
    constructor
    · rintro ⟨x,xa,rfl⟩
      exact (graph x xa _).mpr rfl
    · exact clean z
  exact ⟨g',(real _).mpr ⟨eq.symm ▸ qt,gm⟩,own_graph W.dbl im⟩

#print axioms relative_piece
#check relative_piece

end LaverCopy.Traces.Cumulative
