import FiniteOrderCollapsing.PRA.LazyPRAModelBackward
set_option linter.unusedSimpArgs false
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M]

def semOK (a d : M) := semW (fieldM 1 a) ∧ verifyM (fieldM 2 a) d=S (majorM (fieldM 1 a))
theorem semOKBuild (w n d : M) (hw : semW w) (hv : verifyM n d=S (majorM w)) : semOK (answerM w n) d := by
  unfold semOK answerM
  simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  exact ⟨hw,hv⟩

theorem evalAppRawM {d fv xv v a b c : M} (hd : fieldM 0 d=lit 1) (he : fieldM 0 (fieldM 1 d)=lit 2)
    (hf : verifyM a (nodeM 1 [fieldM 1 (fieldM 1 d),fieldM 2 d])=S fv)
    (hx : verifyM b (nodeM 1 [fieldM 2 (fieldM 1 d),fieldM 2 d])=S xv)
    (hc : verifyM c (nodeM 3 [fv,xv])=S v) :
    verifyM (((a⊕ₚ b)⊕ₚ c)⊕ₚ lit 4) d=S v := by
  have hs : at1 optStepPR (stateM d Z)=stateM (nodeM 2 [nodeM 1 [fieldM 1 (fieldM 1 d),fieldM 2 d],
    nodeM 1 [fieldM 2 (fieldM 1 d),fieldM 2 d]]) Z := by
    rw [optState,whModelE,hd]
    simp only [selectM,litEqIff,Nat.one_ne_zero,ite_false,ite_true,eq_self,evalRuleM,he,show 2≠0 by decide,show 2≠1 by decide]
  have h := prependReceiptM hs (applyReceiptM hf hx hc)
  rw [applyCountM] at h;exact h

theorem closureRawM {d n v : M} (hd : fieldM 0 d=lit 3) (hf : fieldM 0 (fieldM 1 d)=Z)
    (h : verifyM n (nodeM 1 [fieldM 1 (fieldM 1 d),consN (fieldM 2 d) (fieldM 2 (fieldM 1 d))])=S v) :
    verifyM (S n) d=S v := by
  apply prependReceiptM ?_ h
  rw [optState,whModelE,hd]
  simp only [selectM,litEqIff,show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,ite_false,ite_true,eq_self,invokeRuleM,show fieldM 0 (fieldM 1 d)=lit 0 from hf]

theorem iteratorRawM {d n v : M} (hd : fieldM 0 d=lit 3) (hf : fieldM 0 (fieldM 1 d)=lit 2)
    (h : verifyM n (nodeM 4 [fieldM 1 (fieldM 1 d),fieldM 2 (fieldM 1 d),nodeM 0 [fieldM 2 d]])=S v) :
    verifyM (S n) d=S v := by
  apply prependReceiptM ?_ h
  rw [optState,whModelE,hd]
  simp only [selectM,litEqIff,show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,ite_false,ite_true,eq_self,invokeRuleM,hf,show 2≠0 by decide,show 2≠1 by decide]

theorem accumRawM {d a c y v : M} (hd : fieldM 0 d=lit 4) (hn : fieldM 1 d≠Z)
    (hi : verifyM a (nodeM 4 [P (fieldM 1 d),fieldM 2 d,fieldM 3 d])=S y)
    (hc : verifyM c (nodeM 3 [fieldM 2 d,y])=S v) :
    verifyM ((a⊕ₚ c)⊕ₚ lit 4) d=S v := by
  have hs : at1 optStepPR (stateM d Z)=stateM (nodeM 2 [nodeM 0 [fieldM 2 d],nodeM 4 [P (fieldM 1 d),fieldM 2 d,fieldM 3 d]]) Z := by
    rw [optState,whModelE,hd]
    simp only [selectM,litEqIff,show 4≠0 by decide,show 4≠1 by decide,show 4≠2 by decide,show 4≠3 by decide,ite_false,ite_true,eq_self,iterRuleM,hn]
  have h := prependReceiptM hs (applyReceiptM (headReceiptM _) hi hc)
  rw [applyCountM Z a c,addZero] at h;exact h

theorem joinRawM {d : M} (hd : fieldM 0 d=lit 3) (hf : fieldM 0 (fieldM 1 d)=lit 3) :
    verifyM O d=S (nodeM 3 [nodeM 1 [fieldM 1 (fieldM 1 d),fieldM 2 d]]) := by
  apply prependReceiptM ?_ (headReceiptM _)
  rw [optState,whModelE,hd]
  simp only [selectM,litEqIff,show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,ite_false,ite_true,eq_self,invokeRuleM,hf]

theorem finishAppSound {s d a : M} (hs : fieldM 0 s=lit 0) (hb : backAppM s d≠Z)
    (ha : semOK a (P (backAppM s d))) : semOK (at2 finishOnePR s a) d := by
  unfold backAppM at hb ha
  dsimp only at hb ha
  split at hb
  · rename_i hd
    simp only [hd,ite_true] at ha
    split at hb
    · rename_i he
      simp only [he,ite_true] at ha
      let f := verifyM (fieldM 1 s) (nodeM 1 [fieldM 1 (fieldM 1 d),fieldM 2 d])
      let x := verifyM (fieldM 2 s) (nodeM 1 [fieldM 2 (fieldM 1 d),fieldM 2 d])
      by_cases hzf : f=Z
      · change (if f=Z then Z else _ )≠Z at hb
        simp only [hzf,eq_self,ite_true] at hb
        exact False.elim (hb rfl)
      · by_cases hzx : x=Z
        · change (if f=Z then Z else if x=Z then Z else _)≠Z at hb
          simp only [hzf,hzx,ite_false,eq_self,ite_true] at hb;exact False.elim (hb rfl)
        · change semOK a (P (if f=Z then Z else if x=Z then Z else S (nodeM 3 [P f,P x]))) at ha
          simp only [hzf,hzx,ite_false,predS] at ha
          rw [finishOneE,hs]
          simp only [selectM,eq_self,ite_true]
          exact semOKBuild _ _ _ ha.1 (evalAppRawM hd he (pos hzf).symm (pos hzx).symm ha.2)
    · exact False.elim (hb rfl)
  · exact False.elim (hb rfl)

theorem finishClosSound {s d a : M} (hs : fieldM 0 s=lit 1) (hb : backClosM d≠Z)
    (ha : semOK a (P (backClosM d))) : semOK (at2 finishOnePR s a) d := by
  unfold backClosM at hb ha
  dsimp only at hb ha
  split at hb
  · rename_i hd
    simp only [hd,ite_true] at ha
    split at hb
    · rename_i hf
      simp only [hf,eq_self,ite_true,predS] at ha
      rw [finishOneE,hs]
      simp only [selectM,litEqIff,Nat.one_ne_zero,ite_false,ite_true,eq_self]
      exact semOKBuild _ _ _ ha.1 (closureRawM hd hf ha.2)
    · exact False.elim (hb rfl)
  · exact False.elim (hb rfl)

theorem finishIterSound {s d a : M} (hs : fieldM 0 s=lit 2) (hb : backIterM d≠Z)
    (ha : semOK a (P (backIterM d))) : semOK (at2 finishOnePR s a) d := by
  unfold backIterM at hb ha
  dsimp only at hb ha
  split at hb
  · rename_i hd
    simp only [hd,ite_true] at ha
    split at hb
    · rename_i hf
      simp only [hf,eq_self,ite_true,predS] at ha
      rw [finishOneE,hs]
      simp only [selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,ite_false,ite_true,eq_self]
      exact semOKBuild _ _ _ ha.1 (iteratorRawM hd hf ha.2)
    · exact False.elim (hb rfl)
  · exact False.elim (hb rfl)

theorem finishAccumSound {s d a : M} (hs : fieldM 0 s=lit 3) (hb : backAccumM s d≠Z)
    (ha : semOK a (P (backAccumM s d))) : semOK (at2 finishOnePR s a) d := by
  unfold backAccumM at hb ha
  dsimp only at hb ha
  split at hb
  · rename_i hd
    simp only [hd,ite_true] at ha
    split at hb
    · exact False.elim (hb rfl)
    · rename_i hn
      simp only [hn,ite_false] at ha
      split at hb
      · rename_i hx
        simp only [hx,eq_self,ite_true] at ha
        split at hb
        · exact False.elim (hb rfl)
        · rename_i hy
          simp only [hy,ite_false,predS] at ha
          rw [finishOneE,hs]
          simp only [selectM,litEqIff,show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,ite_false,ite_true,eq_self]
          exact semOKBuild _ _ _ ha.1 (accumRawM hd hn (pos hy).symm ha.2)
      · exact False.elim (hb rfl)
  · exact False.elim (hb rfl)

theorem finishJoinSound {s d a : M} (hs : fieldM 0 s=lit 4) (hb : backJoinedM s d≠Z)
    (ha : semOK a (P (backJoinedM s d))) : semOK (at2 finishOnePR s a) d := by
  unfold backJoinedM at hb ha
  dsimp only at hb ha
  split at hb
  · rename_i hd
    simp only [hd,ite_true] at ha
    split at hb
    · rename_i hf
      simp only [hf,eq_self,ite_true] at ha
      split at hb
      · rename_i hh
        simp only [hh,eq_self,ite_true] at ha
        split at hb
        · rename_i hx
          simp only [hx,eq_self,ite_true] at ha
          split at hb
          · rename_i hy
            simp only [hy,eq_self,ite_true,predS] at ha
            rw [finishOneE,hs]
            simp only [selectM,litEqIff,show 4≠0 by decide,show 4≠1 by decide,show 4≠2 by decide,show 4≠3 by decide,ite_false,ite_true,eq_self]
            apply semOKBuild
            · apply semJoin _ _ _ _ ha.1
              exact memberReceiptM hy ha.2
            · rw [majorNode3,joinRawM hd hf,hh,hx]
          · exact False.elim (hb rfl)
        · exact False.elim (hb rfl)
      · exact False.elim (hb rfl)
    · exact False.elim (hb rfl)
  · exact False.elim (hb rfl)

theorem finishSoundOne {s d a : M} (hb : backM s d≠Z) (ha : semOK a (P (backM s d))) :
    semOK (at2 finishOnePR s a) d := by
  rw [backwardE] at hb ha
  simp only [selectM] at hb ha
  by_cases h0 : fieldM 0 s=lit 0
  · simp only [h0,eq_self,ite_true] at hb ha;exact finishAppSound h0 hb ha
  · simp only [h0,ite_false] at hb ha
    by_cases h1 : fieldM 0 s=lit 1
    · simp only [h1,eq_self,ite_true] at hb ha;exact finishClosSound h1 hb ha
    · simp only [h1,ite_false] at hb ha
      by_cases h2 : fieldM 0 s=lit 2
      · simp only [h2,eq_self,ite_true] at hb ha;exact finishIterSound h2 hb ha
      · simp only [h2,ite_false] at hb ha
        by_cases h3 : fieldM 0 s=lit 3
        · simp only [h3,eq_self,ite_true] at hb ha;exact finishAccumSound h3 hb ha
        · simp only [h3,ite_false] at hb ha
          by_cases h4 : fieldM 0 s=lit 4
          · simp only [h4,eq_self,ite_true] at hb ha;exact finishJoinSound h4 hb ha
          · simp only [h4,ite_false] at hb;exact False.elim (hb rfl)


def semFinishState (out st : M) := backChainM (F st) out≠Z ∧ semOK (G st) (P (backChainM (F st) out))

theorem finishInvariantStep (out st : M) (h : semFinishState out st) :
    semFinishState out (at1 finishStepPR st) := by
  rw [finishStepE]
  split
  · exact h
  · rename_i hz
    obtain ⟨hb,ha⟩ := h
    have he := consDecode hz
    have hback : backChainM (F st) out=backItemM (head (F st)) (backChainM (tail (F st)) out) := by
      conv => lhs;rw [←he,backChainCons]
    rw [hback,backItemE] at hb ha
    by_cases hnext : backChainM (tail (F st)) out=Z
    · simp only [hnext,eq_self,ite_true] at hb;exact False.elim (hb rfl)
    · simp only [hnext,ite_false] at hb ha
      unfold semFinishState
      rw [fstPair,sndPair]
      exact ⟨hnext,finishSoundOne hb ha⟩

theorem finishSoundM {p out a : M} (hb : backChainM p out≠Z) (ha : semOK a (P (backChainM p out))) :
    semOK (finishM p a) out := by
  let init := pairN p a
  have hi : semFinishState out init := by unfold semFinishState init;rw [fstPair,sndPair];exact ⟨hb,ha⟩
  have h : semFinishState out (run finishStepPR p init) := by
    refine Model.induction (fun n => semFinishState out (run finishStepPR n init))
      (by unfold semFinishState semOK semW semM backChainM fieldM verifyM majorM;pra_matrix) ?_ ?_ p
    · rw [runZ];exact hi
    · intro n hn;rw [runS];exact finishInvariantStep _ _ hn
  have hf : F (run finishStepPR p init)=Z := by
    change F (foldStateM finishStepPR p p a)=Z
    rw [foldRestM finishFoldEq,selfNil]
  unfold semFinishState at h
  rw [hf,backChainNil,predS] at h
  rw [finishE]
  exact h.2

#print axioms finishSoundM

#print axioms finishSoundOne
end
end FiniteTrace.LazyNumeric

