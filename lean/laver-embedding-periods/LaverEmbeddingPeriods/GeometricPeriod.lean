import LaverEmbeddingPeriods.TraceCarrier
import LaverEmbeddingPeriods.TraceEnd

/-! From elementary maps and cofinal geometric excerpts to a concrete
canonical period bound. This is an ambient theorem, not a PA proof. -/
set_option autoImplicit false
open LaverCopy.SetImage
open LaverTools.FiniteLD.Doubling

namespace LaverCopy.Traces
universe u v
variable {V : Type u} {Index : Type v} {m : Rel V} {d : V → V → V}
  {D cap : V} {L o : Index → V} {A : Family V}

variable (W : Tower m d D cap L o) (adm : Admissible m D L o A)
  (s : Supply m d D cap L A) (hid : A D id)

include W adm hid

theorem identity (x : Carrier m D cap A) :
    crit x = cap ↔ x = unit W hid := by
  rw [critical_id W adm]
  exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩

theorem proper_critical (x : Carrier m D cap A) (ne : x ≠ unit W hid) :
    m (crit x) cap :=
  (crit_spec x).1.elim id (fun eq => False.elim (ne ((identity W adm hid x).mp eq)))

include s

theorem represented (x : Carrier m D cap A) {M : V} {F : V → V}
    (f : A M F) (eq : x.val = read m D F) :
    Trace.Represents (product W adm s) (unit W hid) (SetImage.Sub m) crit cap x F := by
  have a := (adm _ _ f).1
  constructor
  · intro y z hy hz
    exact a.2.2.2.1.order W.trans a.2.2.1
      (W.low _ (proper_critical W adm hid y hy)) (W.low _ (proper_critical W adm hid z hz))
  · intro y hy
    obtain ⟨t,sg,h⟩ := W.minimum a (crit_spec y) (proper_critical W adm hid y hy)
    rw [←eq] at sg
    have ct := (crit_spec (product W adm s x y)).unique sg W.ext W.ord
    rw [ct]
    exact h

/-- No finite table, LD law, product action, minimum-height function
or clipped critical law is supplied. The geometric inputs, in particular
the supply of genuine lifted elementary graphs, remain explicit. -/
theorem geometric_period {N : V} {J : V → V} (j : A N J)
    (l : Nat) (a : Nat → V)
    (origin : Segment m cap (read m D J) (a 0))
    (next : ∀ i, i ≤ l → J (a i) = a (i+1))
    (proper : ∀ i, i ≤ l → m (a i) cap) (last : a (l+1) = cap) :
    ∃ n, 1 ≤ n ∧ 2^g l ≤ (firstPhase n).period := by
  let gen : Carrier m D cap A := ⟨read m D J,⟨a 0,origin⟩,N,J,j,rfl⟩
  have start : crit gen = a 0 := (crit_spec gen).unique origin W.ext W.ord
  refine Trace.finiteTrace (rel:=SetImage.Sub m) (falls d L gen) (foundation W adm s gen)
    id (fall_is_step W adm s hid gen) (left_id W adm s hid) (left_distrib W adm s)
    (fun _ _ _ => incl_trans) (incl cap) (identity W adm hid)
    ?_ (represented W adm s hid gen j rfl) l a start next ?_ last
  · intro x _
    obtain ⟨M,F,f,eq⟩ := x.property.2
    exact ⟨F,represented W adm s hid x f eq⟩
  · intro i le bad
    exact no_self W.wf _ (bad _ (proper _ le))

#check geometric_period
#print axioms represented
#print axioms geometric_period

end LaverCopy.Traces
