import L2Logic.Beeping.Sentences
import L2Logic.PAEmbedding
import L2Logic.Pi11CABI.Soundness
import PALogic.MarkedTrace

/-! Marked-beeping semantic and deductive controls, separate from the theory. -/
set_option autoImplicit false

namespace L2Logic
open PALogic PALogic.Spec PALogic.Spec.PA PALogic.PATrace PALogic.PAControls L2

theorem infiniteMarkedBeepingSentence_exact
    (M : Spec.Machine) (qMark : Nat) (symMark : Bool) :
    L2.SentenceTrue (infiniteMarkedBeepingSentence M qMark symMark) ↔
      Spec.MarkedBeepsInfinitelyOften M qMark symMark := by
  unfold infiniteMarkedBeepingSentence
  rw [ofPA_sentenceTrue_iff, markedBeepsInfinitelyOftenForm_exact]

theorem infiniteMarkedBeepingManyTimesSentence_exact
    (M : Spec.Machine) (qMark : Nat) (symMark : Bool) :
    L2.SentenceTrue (infiniteMarkedBeepingManyTimesSentence M qMark symMark) ↔
      Spec.MarkedBeepsInfinitelyManyTimes M qMark symMark := by
  unfold infiniteMarkedBeepingManyTimesSentence
  rw [ofPA_sentenceTrue_iff, markedBeepsInfinitelyManyTimesForm_exact]

theorem notEventuallySilentMarkedSentence_exact
    (M : Spec.Machine) (qMark : Nat) (symMark : Bool) :
    L2.SentenceTrue (notEventuallySilentMarkedSentence M qMark symMark) ↔
      Spec.MarkedBeepsInfinitelyOften M qMark symMark := by
  unfold notEventuallySilentMarkedSentence
  rw [ofPA_sentenceTrue_iff, markedNotEventuallySilentForm_exact]

theorem pi11_cabi_derives_finite_marked_beep
    (M : Spec.Machine) (qMark : Nat) (symMark : Bool) (t : Nat)
    (h : Spec.MarkedBeepAt M qMark symMark t) :
    Pi11CABI.Derives (L2.ofPA (Spec.markedBeepAtNumeralForm M qMark symMark t)) :=
  pa_embeds_in_pi11_cabi (pa_derives_finite_marked_beep M qMark symMark t h)

theorem pi11_cabi_derives_trivial_marked_beeper :
    Pi11CABI.Derives (infiniteMarkedBeepingSentence Spec.trivialBeeper 0 false) :=
  pa_embeds_in_pi11_cabi pa_derives_trivial_marked_beeper

theorem pi11_cabi_derives_notEventuallySilent_iff
    (M : Spec.Machine) (qMark : Nat) (symMark : Bool) :
    Pi11CABI.Derives (notEventuallySilentMarkedSentence M qMark symMark) ↔
      Pi11CABI.Derives (infiniteMarkedBeepingSentence M qMark symMark) :=
  ⟨fun h => Pi11CABI.Derives.mp
      (pa_embeds_in_pi11_cabi (markedNotEventuallySilent_imp_infinitelyOften M qMark symMark)) h,
   fun h => Pi11CABI.Derives.mp
      (pa_embeds_in_pi11_cabi (markedInfinitelyOften_imp_notEventuallySilent M qMark symMark)) h⟩

theorem pi11_cabi_not_derives_neg_infiniteMarkedBeeping
    (M : Spec.Machine) (qMark : Nat) (symMark : Bool)
    (h : Spec.MarkedBeepsInfinitelyOften M qMark symMark) :
    ¬ Pi11CABI.Derives (.neg (infiniteMarkedBeepingSentence M qMark symMark)) := by
  intro hder
  have htrue := (infiniteMarkedBeepingSentence_exact M qMark symMark).mpr h
    PAControls.env0 (fun _ _ => False)
  exact pi11_cabi_sound hder PAControls.env0 (fun _ _ => False) htrue

theorem pi11_cabi_not_derives_neg_infiniteMarkedBeepingManyTimes
    (M : Spec.Machine) (qMark : Nat) (symMark : Bool)
    (h : Spec.MarkedBeepsInfinitelyManyTimes M qMark symMark) :
    ¬ Pi11CABI.Derives (.neg (infiniteMarkedBeepingManyTimesSentence M qMark symMark)) := by
  intro hder
  have htrue := (infiniteMarkedBeepingManyTimesSentence_exact M qMark symMark).mpr h
    PAControls.env0 (fun _ _ => False)
  exact pi11_cabi_sound hder PAControls.env0 (fun _ _ => False) htrue

end L2Logic
