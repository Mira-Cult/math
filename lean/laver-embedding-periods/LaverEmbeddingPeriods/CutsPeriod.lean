import LaverEmbeddingPeriods.TarskiCut
import LaverEmbeddingPeriods.UniformBound
import LaverEmbeddingPeriods.BoundedGraphPeriod

/-! Cofinal elementary cuts from the larger elementary rank, not an
additional hypothesis about each individual map or a selection principle. -/
set_option autoImplicit false
open LaverCopy.SetImage
open LaverTools.FiniteLD.Doubling

namespace LaverCopy.Traces
universe u v
variable {V : Type u} {Index : Type v} {m : Rel V} {d : V → V → V}
    {D N cap : V} {L o : Index → V} {J : V → V}

theorem elementary_cuts (W : Tower m d D cap L o) (rank : Ranked m D L o)
    (full : Full m cap o) (step : StepUp m D L o)
    (cf : CountablyBounded m cap) (tr : Transitive m N)
    (dN : m D N) (inclN : Elementary m D N id) :
    Cuts m D cap L o :=
  cuts_from_collection W rank full step cf (W.toLayers.collection tr dN inclN)

theorem cuts_period (W : Tower m d D cap L o) (rank : Ranked m D L o)
    (full : Full m cap o) (step : StepUp m D L o)
    (cf : CountablyBounded m cap) (tr : Transitive m N)
    (dN : m D N) (inclN : Elementary m D N id)
    (q : Form) (qD : Quoter m d D q) (qN : Quoter m d N q)
    (E : Elementary m D N J)
    (pieces : ∀ i, ∃ g, m g N ∧ Graph m d (L i) g J)
    (l : Nat) (a : Nat → V)
    (fixed : ∀ x, m x (a 0) → J x=x)
    (next : ∀ i, i ≤ l → J (a i) = a (i+1))
    (proper : ∀ i, i ≤ l → m (a i) cap) (last : a (l+1) = cap) :
    ∃ n, 1 ≤ n ∧ 2^g l ≤ (firstPhase n).period :=
  bounded_graph_period W rank cf (elementary_cuts W rank full step cf tr dN inclN)
    tr dN inclN q qD qN E pieces l a fixed next proper last

#print axioms elementary_cuts
#print axioms cuts_period
#check cuts_period

end LaverCopy.Traces
