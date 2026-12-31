import ParameterFreeReadersRank.CompiledCutRank
import ParameterFreeReadersCoding.ChronologicalDrawTree

namespace ParameterFreeReaders.Buchholz
open OrdinalAnalysis

/-- Actual query transcripts retain the canonical addressed questions
while the microstep witness is the checked compiled reader itself. -/
def ChronologicalReader.cutActualReach {m k} (d : ChronologicalReader (presentationPR m k) m)
    (t : (Chronological.problem (CutLT m k)).Transcript) : Prop :=
  ∃ g : Nat → Nat, t=Chronological.transcript g t.length ∧
    d.DrawPrefix (CPS.streamPrefix g t.length)

theorem ChronologicalReader.cutActualReachExact {m k} (d : ChronologicalReader (presentationPR m k) m)
    (t : (Chronological.problem (CutLT m k)).Transcript) :
    d.cutActualReach t ↔ ∃ g : Nat → Nat,
      (Chronological.problem (CutLT m k)).Reachable (Chronological.strategy (CutLT m k)) g t := by
  constructor
  · rintro ⟨g,he,hp⟩
    have hvalid := (d.drawPrefixExact _).mp hp
    refine ⟨g,?_⟩
    rw [he]
    apply Chronological.reachable_until
    intro i hi
    have hlen : i+2<t.length := by omega
    have h := hvalid i (by rw [CPS.prefixLength]; omega)
    rw [CPS.prefixLookup g t.length (i+1) (by omega),CPS.prefixLookup g t.length i (by omega)] at h
    exact h
  · rintro ⟨g,hg⟩
    refine ⟨g,Chronological.reachable_canonical _ hg,(d.drawPrefixExact _).mpr ?_⟩
    intro i hi
    rw [CPS.prefixLength] at hi
    rw [CPS.prefixLookup g t.length (i+1) (by omega),CPS.prefixLookup g t.length i (by omega)]
    exact Chronological.reachable_prefix_descends _ hg i hi

/-- A child is an actual reachable compiled draw transcript extending
the parent by one numerical reply. -/
def ChronologicalReader.cutActualStep {m k} (d : ChronologicalReader (presentationPR m k) m)
    (u t : (Chronological.problem (CutLT m k)).Transcript) : Prop :=
  ∃ a, u=t++[(Chronological.one t.length,[a])] ∧ d.cutActualReach u

theorem ChronologicalReader.cutActualStepExact {m k} (d : ChronologicalReader (presentationPR m k) m)
    (u t : (Chronological.problem (CutLT m k)).Transcript) :
    d.cutActualStep u t ↔
      (Chronological.problem (CutLT m k)).step (Chronological.strategy (CutLT m k)) u t := by
  constructor
  · rintro ⟨a,he,hr⟩
    obtain ⟨g,hg⟩ := (d.cutActualReachExact u).mp hr
    cases hg with
    | initial => simp at he
    | @query t' q ht hq =>
      have hpre := congrArg List.dropLast he
      simp at hpre
      subst t'
      exact ⟨g,q,ht,hq,rfl⟩
  · rintro ⟨g,q,ht,hq,rfl⟩
    have eq := Chronological.request_index (CutLT m k) t hq
    subst q
    exact ⟨g t.length,rfl,(d.cutActualReachExact _).mpr ⟨g,.query ht hq⟩⟩

theorem ChronologicalReader.cutActualRelation {m k} (d : ChronologicalReader (presentationPR m k) m) :
    d.cutActualStep =
      (Chronological.problem (CutLT m k)).step (Chronological.strategy (CutLT m k)) := by
  funext u t
  exact propext (d.cutActualStepExact u t)

/-- Actual compiled query rank is the order type of the explicit
finite-cut presentation, conditional only on the supplied materialized
TI program and its realization certificate. No rank bound occurs
in that certificate. -/
theorem ChronologicalReader.cutActualQueryRank {m k} (d : ChronologicalReader (presentationPR m k) m)
    (hm : 0<m) (hk : 0<k) :
    let := presentationWellOrder m k hm hk
    let : WellFounded d.cutActualStep := d.cutActualRelation ▸
      OrdinalAnalysis.ReadingAdversary.correct_wf
        (OrdinalAnalysis.Chronological.correct (CutLT m k) (presentationWF m k hm hk))
    WellFounded.rank d.cutActualStep [] = Ordinal.type (presentationRelation m k) := by
  let := presentationWellOrder m k hm hk
  let wf : WellFounded d.cutActualStep := d.cutActualRelation ▸
    OrdinalAnalysis.ReadingAdversary.correct_wf
      (OrdinalAnalysis.Chronological.correct (CutLT m k) (presentationWF m k hm hk))
  change @WellFounded.rank _ d.cutActualStep wf []=_
  have transport {r s : (Chronological.problem (CutLT m k)).Transcript →
      (Chronological.problem (CutLT m k)).Transcript → Prop}
      (h : r=s) (hr : WellFounded r) (hs : WellFounded s) :
      @WellFounded.rank _ r hr [] = @WellFounded.rank _ s hs [] := by
    cases h
    rfl
  let hc := ReadingAdversary.correct_wf (Chronological.correct (CutLT m k) (presentationWF m k hm hk))
  exact (transport d.cutActualRelation wf hc).trans (chronologicalCutRank m k hm hk)

#print axioms ChronologicalReader.cutActualStepExact
#print axioms ChronologicalReader.cutActualQueryRank

end ParameterFreeReaders.Buchholz
