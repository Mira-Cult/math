import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardConventionalUpper
import GradedClocks.ClosedOpening.Numerical.Ranks
import GradedClocks.ClosedOpening.Numerical.Arrow
import ArrowFloorExact
import KBRankUpper
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical
open Aperture.Tree Aperture.KB Aperture.KB.OrdinalUpper Aperture.Batch
open NativeQuery.TreeOrdinalInterpretation Ordinal
open scoped Ordinal
noncomputable section

private theorem arrowBranchCongr {R S : Rules Nat Nat} (e : R=S)
    (keep : Op Nat Nat→Bool) (a : Acc (Edge R) (start : State Nat Nat))
    (b : Acc (Edge S) (start : State Nat Nat)) :
    branch keep start a = branch keep start b := by cases e; rfl

theorem directArrowRankStrict (d : Nat) (full : Bool) :
    rank (branch (fun op => full || Graded.prompt op) start
      (accessible (arrowStops d))) < ε₀ := by
  have h := ArrowFloor.physicalFloorStrict d full
  unfold ArrowFloor.cap at h
  rw [arrowBranchCongr (arrowBoard d) _ _ _]
  exact h

theorem directHistoryRankStrict (n d : Nat)
    (he : (ε₀ : Ordinal.{0})≤ParameterFreeReaders.Buchholz.countableBuchholzOrdinal) :
    rank (histories n d true [])<ParameterFreeReaders.Buchholz.countableBuchholzOrdinal := by
  by_cases hn : n=0
  · subst n
    exact (mono (bottomSame d true).1).trans_lt ((directArrowRankStrict d true).trans_le he)
  · rcases (Controls.bundled n d true (Nat.pos_of_ne_zero hn)).1 with a|b
    · exact (mono a.1).trans_lt ((directArrowRankStrict d true).trans_le he)
    · exact (mono b.1).trans_lt (DirectReader.actualBoardConventionalStrict n d)
theorem directAcceptedValid (n d : Nat) (w v : Word) (h : accepts n d (w++v)) :
    valid (histories n d true w) v := by
  induction v generalizing w with
  | nil => cases histories n d true w <;> rfl
  | cons i v ih =>
    have e : accepts n d (w++[i]) := parts (by simpa only [List.append_assoc,List.singleton_append] using h)
    unfold histories
    rw [WellFounded.fix_eq]
    classical
    change valid (if h : ∃ a, accepts n d (w++[a]) then
      if true || atPrompt d w then .node (fun a=>if accepts n d (w++[a]) then histories n d true (w++[a])
        else histories n d true (w++[h.choose])) else _ else .leaf) (i::v)
    rw [dite_eq_left ⟨i,e⟩]
    simp only [Bool.true_or,ite_true,valid,e]
    exact ih (w++[i]) (by simpa only [List.append_assoc,List.singleton_append] using h)

def directSmallLabel (n d i : Nat) : Ordinal.{0} :=
  if accepts n d (unpack i) then ω+position (histories n d true []) (unpack i) else i

theorem directSmallLabelStrict (n d : Nat) {i j : Nat} (h : (K n d).lt i j) :
    directSmallLabel n d i < directSmallLabel n d j := by
  change kbBefore n d i j=true at h
  unfold directSmallLabel
  cases e:accepts n d (unpack i) <;> cases f:accepts n d (unpack j) <;>
    simp [kbBefore,e,f] at h ⊢
  · exact_mod_cast h
  · exact (natCast_lt_omega0 i).trans_le le_self_add
  · exact positionStrict _ _ _ (directAcceptedValid n d [] _ e) (directAcceptedValid n d [] _ f) h

theorem directOrderStrictOfRank (n d : Nat) (a : Ordinal.{0})
    (eps : ω^a=a) (om : ω<a) (h : rank (histories n d true [])<a) :
    Ordinal.type (K n d).lt < a := by
  let t := histories n d true []
  have ap : IsPrincipal (·+·) a := by
    rw [←eps]
    exact isPrincipal_add_omega0_opow _
  have mp : IsPrincipal (·*·) a := by
    have eq : ω^ω^a=a := by rw [eps,eps]
    rw [←eq]
    exact isPrincipal_mul_omega0_opow_opow a
  have wb : weight t<a := by
    unfold weight
    have p : ω*rank t+1<a := ap (mp om h) (one_lt_omega0.trans om)
    rw [←eps]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr p
  have ub (i : Nat) : directSmallLabel n d i < ω+weight t := by
    unfold directSmallLabel
    split
    · rename_i e
      exact add_lt_add_right (positionBound t _ (directAcceptedValid n d [] _ e)) ω
    · exact (natCast_lt_omega0 i).trans_le le_self_add
  exact (typeBound _ _ (directSmallLabelStrict n d) _ ub).trans_lt (ap om wb)


theorem directHistoryTypeStrict (n d : Nat)
    (he : (ε₀ : Ordinal.{0})≤ParameterFreeReaders.Buchholz.countableBuchholzOrdinal)
    (hf : ω^ParameterFreeReaders.Buchholz.countableBuchholzOrdinal=ParameterFreeReaders.Buchholz.countableBuchholzOrdinal) :
    Ordinal.type (K n d).lt<ParameterFreeReaders.Buchholz.countableBuchholzOrdinal :=
  directOrderStrictOfRank n d _ hf ((omega0_lt_epsilon 0).trans_le he)
    (directHistoryRankStrict n d he)

#print axioms directHistoryRankStrict
#print axioms directHistoryTypeStrict
end
end Aperture.Graded.Port.Numerical
