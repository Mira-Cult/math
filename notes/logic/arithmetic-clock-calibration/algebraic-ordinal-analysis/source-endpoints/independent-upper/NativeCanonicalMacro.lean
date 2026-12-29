import NativeSyntaxModel
import NativeChurchTask
namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
open Aperture.MarkerAddress Aperture.MarkerAddress.Model
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

def CanonState (st : X) :=
  Aperture.PRA.G st ≠ Z → Canon .sources (F st) ∧ Canon .term (P (Aperture.PRA.G st))

theorem canonSilentPreserve (st : X) (h : CanonState st) :
    CanonState (at1 (silentStepPR sourceRelPR) st) := by
  let w := F st
  let k := Aperture.PRA.G st
  have e : st = pairN w k := (Specialize.decode st).symm
  unfold CanonState at h ⊢
  rw [e,sndPair,fstPair] at h
  rw [e]
  intro hlive
  by_cases hk : k = Z
  · rw [hk,silentZero,sndPair] at hlive
    exact False.elim (hlive rfl)
  · by_cases hw : w = Z
    · rw [hw,silentNil,sndPair,fstPair]
      exact ⟨by simpa only [hw] using (h hk).1,(h hk).2⟩
    · obtain ⟨_,_,_,he⟩ := silentStepModel sourceRelPR w k hw hk hlive
      obtain ⟨hs,ht⟩ := canonSourcesFields w (h hk).1 hw
      rw [he,sndPair,fstPair,predS]
      exact ⟨ht,(canonSourceFields _ hs).2⟩

theorem canonSilentRun (st j : X) (h : CanonState st) :
    CanonState (run (silentStepPR sourceRelPR) j st) := by
  refine Model.induction (fun j => CanonState (run (silentStepPR sourceRelPR) j st))
    (by unfold CanonState Canon flagN; pra_matrix) ?_ ?_ j
  · rwa [runZ]
  · intro j ih
    rw [runS]
    exact canonSilentPreserve _ ih

/-- Every live reached source state of the actual macro with a
canonical macro receipt is canonical, including intermediate silent
steps at arbitrary nonstandard indices. -/
theorem canonMacroPrefix (qu : PR 1) (t n c j : X)
    (hc : Canon .macro c) (hm : at3 (macroPR qu sourceRelPR) t n c ≠ Z)
    (hj : j ≤ₚ l (r c)) :
    Canon .sources (F (run (silentStepPR sourceRelPR) j (at3 (macroInitPR qu sourceRelPR) t n c))) ∧
      Canon .term (P (Aperture.PRA.G (run (silentStepPR sourceRelPR) j (at3 (macroInitPR qu sourceRelPR) t n c)))) := by
  obtain ⟨hs,ht⟩ := canonMacroFields c hc
  obtain ⟨k,hinit,hvalid⟩ := macroInitShape qu sourceRelPR t n c
  have hk := macroAllPrefixesLive qu sourceRelPR _ _ _ Z hm (leZ _)
  rw [runZ,hinit,sndPair] at hk
  have hk' := (hvalid hk).2
  have hst : CanonState (at3 (macroInitPR qu sourceRelPR) t n c) := by
    unfold CanonState
    intro _
    rw [hinit,sndPair,fstPair,hk',predS]
    exact ⟨ht,(canonSourceFields _ hs).2⟩
  exact canonSilentRun _ j hst (macroAllPrefixesLive qu sourceRelPR t n c j hm hj)

theorem canonMacroEndpoints (qu : PR 1) (t n c : X)
    (hc : Canon .macro c) (hm : at3 (macroPR qu sourceRelPR) t n c ≠ Z) :
    Canon .term t ∧ Canon .term (P (at3 (macroPR qu sourceRelPR) t n c)) := by
  obtain ⟨_,he,_,_⟩ := macroInitialGuard qu sourceRelPR _ _ _ hm
  have hbefore := (canonSourceFields _ (canonMacroFields _ hc).1).1
  rw [he] at hbefore
  obtain ⟨hout,_,eq⟩ := macroLive qu sourceRelPR _ _ _ hm
  rw [eq,macroOutModel]
  exact ⟨hbefore,(canonMacroPrefix qu t n c _ hc hm (leR _)).2⟩

theorem canonNativeMacro (qu : PR 1) (t i c : X)
    (h : at3 (statusPR (nativeInterface (macroPR qu sourceRelPR) (syntaxFlagPR .term) (syntaxFlagPR .macro))) t i c ≠ Z) :
    Canon .term t ∧ Canon .macro c ∧
      Canon .term (P (at3 (statusPR (nativeInterface (macroPR qu sourceRelPR) (syntaxFlagPR .term) (syntaxFlagPR .macro))) t i c)) := by
  obtain ⟨ht,hc,he⟩ := nativeStatusModel (macroPR qu sourceRelPR) (syntaxFlagPR .term) (syntaxFlagPR .macro) _ _ _ h
  rw [he] at h ⊢
  exact ⟨ht,hc,(canonMacroEndpoints qu t (Aperture.PRA.G i) c hc h).2⟩

#print axioms canonMacroPrefix
#print axioms canonMacroEndpoints
#print axioms canonNativeMacro
end NativeLongAsk.FinitePlan.Numeric
