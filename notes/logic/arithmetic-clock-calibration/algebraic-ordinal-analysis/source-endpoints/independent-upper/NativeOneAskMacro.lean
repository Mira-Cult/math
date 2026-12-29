import NativeAskTask
import OriginalSeedRecoder.Arithmetic.PRASkip
namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
open Aperture.MarkerAddress Aperture.MarkerAddress.Model Aperture.PRA.Rows
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

theorem labelNotZero (i:X) : at1 (labelReplyPR (.proj 0)) i ≠ Z := by
  unfold at1 labelReplyPR
  rw [twoE,addE,numeralModel,Equations.proj]
  change forkN _ _ ≠ Z
  rw [forkN_eq]
  exact Equations.nz _

theorem sourceAsk (z : X) (h : at1 sourceRelPR z = O)
    (ha : tagN (l z) = lit 5) (hf : tagN (l (l z)) = lit 1) :
    tagN (l (r z)) = lit 2 ∧ l (l (r z)) = l (l z) ∧ tagN (l (r (l (r z)))) = lit 3 ∧
      l (r (r z)) ≠ Z := by
  apply askTask z Z (l z) (l (r z)) (l (r (r (r z)))) (l (r (r z))) Z h (leZ _) _ ha hf
  rw [runZ,initRelModel]
  rfl

theorem sourceBeta (z : X) (h : at1 sourceRelPR z = O)
    (ha : tagN (l z) = lit 2) (hf : tagN (l (l z)) = lit 1)
    (hv : tagN (l (r (l z))) = lit 3)
    (hb : tagN (l (r (l (l z)))) = lit 0)
    (h0 : half (l (l (r (l (l z))))) = Z) :
    tagN (l (r z)) = lit 3 ∧ l (r (r z)) = Z := by
  apply betaIdentityTask z Z (l z) (l (r z)) (l (r (r (r z)))) (l (r (r z))) Z h (leZ _) _ ha hf hv hb h0
  rw [runZ,initRelModel]
  rfl

def idShape (a : X) : Prop :=
    tagN a = lit 1 ∧ tagN (l (r a)) = lit 0 ∧ half (l (l (r a))) = Z

def betaShape (a : X) : Prop :=
    tagN a = lit 2 ∧ idShape (l a) ∧ tagN (l (r a)) = lit 3

def postAskShape (a : X) : Prop := betaShape a ∨ tagN a = lit 3

theorem sourcePostAsk (z : X) (h : at1 sourceRelPR z = O)
    (hs : postAskShape (l z)) :
    tagN (l (r z)) = lit 3 ∧ l (r (r z)) = Z := by
  rcases hs with ⟨h1,⟨h2,h3,h4⟩,h5⟩|hs
  · exact sourceBeta z h h1 h2 h5 h3 h4
  · exact False.elim (rejectsValueSource z hs h)

theorem silentNil (src : PR 1) (k : X) :
    at1 (silentStepPR src) (pairN Z k) = pairN Z k := by
  unfold at1
  rw [silentStep_unfold]
  simp only [chooseE,oneE,Equations.proj,gE,fE,Aperture.PRA.push,Fin.cases_zero,sndPair,fstPair,condZ]
  rcases casesZS k with e|⟨j,e⟩
  · rw [e,condZ]
  · rw [e,condS]

theorem silentPreserves (st : X)
    (h : Aperture.PRA.G st ≠ Z → postAskShape (P (Aperture.PRA.G st))) :
    Aperture.PRA.G (at1 (silentStepPR sourceRelPR) st) ≠ Z →
      postAskShape (P (Aperture.PRA.G (at1 (silentStepPR sourceRelPR) st))) := by
  let w := F st
  let k := Aperture.PRA.G st
  have e : st = pairN w k := (Specialize.decode st).symm
  rw [e] at h ⊢
  rw [sndPair] at h
  intro hn
  by_cases hk : k = Z
  · rw [hk,silentZero,sndPair] at hn
    exact False.elim (hn rfl)
  · by_cases hw : w = Z
    · rw [hw,silentNil,sndPair]
      exact h hk
    · obtain ⟨hr,hs,_,he⟩ := silentStepModel sourceRelPR w k hw hk hn
      have hpost := h hk
      rw [← hr] at hpost
      have hout := (sourcePostAsk (l w) hs hpost).1
      rw [he,sndPair,predS]
      exact .inr hout

theorem silentRunPreserves (st : X)
    (h : Aperture.PRA.G st ≠ Z → postAskShape (P (Aperture.PRA.G st))) (i : X) :
    Aperture.PRA.G (run (silentStepPR sourceRelPR) i st) ≠ Z →
      postAskShape (P (Aperture.PRA.G (run (silentStepPR sourceRelPR) i st))) := by
  refine Model.induction (fun i => Aperture.PRA.G (run (silentStepPR sourceRelPR) i st) ≠ Z →
    postAskShape (P (Aperture.PRA.G (run (silentStepPR sourceRelPR) i st)))) ?_ ?_ ?_ i
  · unfold postAskShape betaShape idShape tagN l r half run
    pra_matrix
  · rwa [runZ]
  · intro i ih
    rw [runS]
    exact silentPreserves _ ih

theorem macroAskOutput (qu : PR 1) (q n c : X) (ha : tagN q = lit 5)
    (hf : idShape (l q))
    (h : at3 (macroPR qu sourceRelPR) q n c ≠ Z) :
      postAskShape (P (at3 (macroPR qu sourceRelPR) q n c)) := by
  obtain ⟨_,hroot,hs,_⟩ := macroInitialGuard qu sourceRelPR q n c h
  have htag : tagN (l (l c)) = lit 5 := by rwa [hroot]
  have hfun : idShape (l (l (l c))) := by rwa [hroot]
  obtain ⟨happ,hhead,hval,_⟩ := sourceAsk (l c) hs htag hfun.1
  have hbeta : betaShape (l (r (l c))) := ⟨happ,hhead ▸ hfun,hval⟩
  obtain ⟨hout,_,he⟩ := macroLive qu sourceRelPR q n c h
  obtain ⟨k,hinit,hvalid⟩ := macroInitShape qu sourceRelPR q n c
  have hk := macroAllPrefixesLive qu sourceRelPR q n c Z h (leZ _)
  rw [runZ,hinit,sndPair] at hk
  have hk' := (hvalid hk).2
  have hp : Aperture.PRA.G (at3 (macroInitPR qu sourceRelPR) q n c) ≠ Z →
    postAskShape (P (Aperture.PRA.G (at3 (macroInitPR qu sourceRelPR) q n c))) := by
    intro _
    rw [hinit,sndPair,hk',predS]
    exact .inl hbeta
  rw [he,macroOutModel]
  apply silentRunPreserves _ hp
  rwa [macroOutModel] at hout

theorem postAskNoMacro (qu tf cf : PR 1) (q i c : X)
    (hq : postAskShape q) :
      at3 (statusPR (nativeInterface (macroPR qu sourceRelPR) tf cf)) q i c = Z := by
  classical
  by_cases h : at3 (statusPR (nativeInterface (macroPR qu sourceRelPR) tf cf)) q i c = Z
  · exact h
  exfalso
  obtain ⟨_,_,e⟩ := nativeStatusModel (macroPR qu sourceRelPR) tf cf q i c h
  rw [e] at h
  obtain ⟨_,he,hs,hl⟩ := macroInitialGuard qu sourceRelPR q (Aperture.PRA.G i) c h
  rw [← he] at hq
  have hz := (sourcePostAsk (l c) hs hq).2
  rw [hz] at hl
  exact labelNotZero _ hl.symm
#print axioms silentRunPreserves
#print axioms macroAskOutput
#print axioms postAskNoMacro
end NativeLongAsk.FinitePlan.Numeric
