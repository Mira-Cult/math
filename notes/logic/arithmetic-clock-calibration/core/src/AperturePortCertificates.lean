import AperturePortInterval

namespace Aperture.PositivePort.Interval
open Descent Tree
variable {k : Nat}

theorem positiveRanks (kg : 3 ≤ k) (full : Bool) (t : T) :
    descent nat ≼ t ∧ Earlier t (Levels.level k full) ↔
      ∃ p, ∃ s : Checked k p, ∃ l : Laws p,
        Same t (descent (source (show 2 ≤ k by omega) s l)) := by
  rw [allRanks kg]
  constructor
  · rintro ⟨i,h⟩
    have s := padChecked (show 2 ≤ k by omega) i.code ⟨i.proof,i.checked⟩
    have l : Laws (pad i.code) := {
      irreflexive := fun x e => i.irreflexive x ((padRun _ _ _).mp e)
      trans := fun a b => (padRun _ _ _).mpr (i.transitive
        ((padRun _ _ _).mp a) ((padRun _ _ _).mp b))
      linear := fun x y => by rw [padRun,padRun];exact i.linear x y }
    refine ⟨pad i.code,s,l,?_⟩
    have e : source (show 2 ≤ k by omega) s l = Levels.order i :=
      orderExt (padRun i.code)
    rw [e];exact h
  · rintro ⟨_,s,l,h⟩
    obtain ⟨i,r⟩ := sameRank (show 2 ≤ k by omega) s l
    exact ⟨i,Tree.trans h.1 r.1,Tree.trans r.2 h.2⟩

theorem unionRanks (full : Bool) (t : T) :
    descent nat ≼ t ∧ Earlier t (Levels.horizon full) ↔
      ∃ k, 3 ≤ k ∧ ∃ i : Levels.Present k, Same t (descent (Levels.order i)) := by
  constructor
  · rintro ⟨s,v⟩
    obtain ⟨k,e⟩ := Classical.not_forall.mp (mt (Levels.horizonSpec full _).mpr v)
    by_cases kg : 3 ≤ k
    · exact ⟨k,kg,(allRanks kg full t).mp ⟨s,fun h => e (fun _ => h)⟩⟩
    · exact (e (fun g => (kg g).elim)).elim
  · rintro ⟨k,g,r⟩
    have h := (allRanks g full t).mpr r
    exact ⟨h.1,fun v => h.2 ((Levels.horizonSpec full _).mp v k g)⟩

theorem unionCertificates (full : Bool) (t : T) :
    descent nat ≼ t ∧ Earlier t (Levels.horizon full) ↔
      ∃ k, ∃ kg : 3 ≤ k, ∃ p, ∃ s : Checked k p, ∃ l : Laws p,
        Same t (descent (source (show 2 ≤ k by omega) s l)) := by
  rw [unionRanks]
  constructor
  · rintro ⟨k,g,u⟩;exact ⟨k,g,(positiveRanks g full t).mp ((allRanks g full t).mpr u)⟩
  · rintro ⟨k,g,u⟩;exact ⟨k,g,(allRanks g full t).mp ((positiveRanks g full t).mpr u)⟩

end Aperture.PositivePort.Interval
