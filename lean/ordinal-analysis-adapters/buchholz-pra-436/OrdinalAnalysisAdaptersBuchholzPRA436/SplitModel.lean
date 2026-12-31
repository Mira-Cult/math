import OrdinalAnalysisAdaptersBuchholzPRA436.DecomposeModel

/-! Exact leading-repeat split, including the native suffix witness, in
arbitrary PRA models. -/
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.PRAModel
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
omit [Ops M] [Model M] in
private theorem push0 {n : Nat} (x : M) (v : Fin n→M) : push x v 0=x := rfl
omit [Ops M] [Model M] in
private theorem push1 {n : Nat} (x y : M) (v : Fin n→M) : push x (push y v) 1=y := rfl
omit [Ops M] [Model M] in
private theorem push2 {n : Nat} (x y z : M) (v : Fin n→M) : push x (push y (push z v)) 2=z := rfl
omit [Ops M] [Model M] in
private theorem push3 {n : Nat} (x y z w : M) (v : Fin n→M) : push x (push y (push z (push w v))) 3=w := rfl

theorem splitStepZero (p n : M) :
    at2 PackedWords.splitStepPR p (pairN n Z)=pairN n Z := by
  unfold at2 PackedWords.splitStepPR
  simp only [chooseE,oneE,gE,Equations.proj,push1,sndPair,condZ]

theorem splitStepCons (p n a w : M) :
    at2 PackedWords.splitStepPR p (pairN n (consN a w))=
      if a=p then pairN (S n) w else pairN n (consN a w) := by
  unfold at2 PackedWords.splitStepPR
  simp only [chooseE,oneE,gE,Equations.proj,push1,sndPair,consN,condS]
  rw [eqIfE']
  simp only [headE,tailE,oneE,fE,gE,Equations.proj,push0,push1,sndPair,fstPair,pairE,incE]
  change (if head (consN a w)=p then pairN (S n) (tail (consN a w))
    else pairN n (consN a w))=_
  rw [headCons,tailCons]
  rfl

def splitLift : PR 1 := pair first (two PackedWords.splitStepPR first second)
def splitMeasurePR : PR 1 := one second second

theorem splitLiftValue (p s : M) :
    at1 splitLift (pairN p s)=pairN p (at2 PackedWords.splitStepPR p s) := by
  unfold at1 splitLift
  simp only [pairE,twoE]
  change pairN (Packed.F (pairN p s)) (at2 PackedWords.splitStepPR (Packed.F (pairN p s)) (Packed.G (pairN p s)))=_
  rw [fstPair,sndPair]

theorem splitMeasureValue (p n w : M) :
    at1 splitMeasurePR (pairN p (pairN n w))=w := by
  unfold at1 splitMeasurePR
  rw [oneE,gE]
  change Packed.G (Packed.G (pairN p (pairN n w)))=_
  rw [sndPair,sndPair]

private theorem splitDecrease (s : M) :
    at1 splitLift s=s ∨ at1 splitMeasurePR (at1 splitLift s)<ₚ at1 splitMeasurePR s := by
  let p := Packed.F s
  let n := Packed.F (Packed.G s)
  let w := Packed.G (Packed.G s)
  have e : s=pairN p (pairN n w) := by unfold p n w; rw [decodePair,decodePair]
  rw [e,splitLiftValue]
  rcases splitWord w with hz|⟨a,u,hu⟩
  · rw [hz,splitStepZero]; exact .inl rfl
  · rw [hu,splitStepCons]
    by_cases hp : a=p
    · rw [ite_eq_left hp,splitMeasureValue,splitMeasureValue]
      exact .inr (leSucc (sndSmall a u))
    · rw [ite_eq_right hp]; exact .inl rfl

def splitLoopPR : PR 3 := .recN (.proj 0) (two PackedWords.splitStepPR (.proj 3) (.proj 0))

theorem splitLoopZero (s p : M) : at3 splitLoopPR Z s p=s := by
  unfold at3 splitLoopPR
  rw [Equations.recZ,Equations.proj]
  rfl

theorem splitLoopSucc (n s p : M) :
    at3 splitLoopPR (S n) s p=at2 PackedWords.splitStepPR p (at3 splitLoopPR n s p) := by
  unfold at3 splitLoopPR
  rw [Equations.recS,twoE,Equations.proj,Equations.proj]
  simp only [push3,push0]

theorem splitRun (p n s : M) :
    Packed.run splitLift n (pairN p s)=pairN p (at3 splitLoopPR n s p) := by
  refine Model.induction (fun n => Packed.run splitLift n (pairN p s)=pairN p (at3 splitLoopPR n s p))
    (by unfold Packed.run; pra_matrix) ?_ ?_ n
  · rw [runZ,splitLoopZero]
  · intro n ih; rw [runS,ih,splitLiftValue,splitLoopSucc]

theorem splitValue (p w : M) :
    Packed.run splitLift w (pairN p (pairN Z w))=pairN p (at2 PackedWords.splitPR p w) := by
  rw [splitRun]
  unfold at2 PackedWords.splitPR
  simp only [threeE,pairE,Equations.proj,push0,push1,Equations.zero]
  rfl

private theorem splitInvariant (p w n : M) :
    let s := at3 splitLoopPR n (pairN Z w) p
    at1 wordTermPR w =
      at2 termAppendPR (at2 termRepeatPR (Packed.F s) p) (at1 wordTermPR (Packed.G s)) := by
  refine Model.induction (fun n => at1 wordTermPR w =
    at2 termAppendPR (at2 termRepeatPR (Packed.F (at3 splitLoopPR n (pairN Z w) p)) p)
      (at1 wordTermPR (Packed.G (at3 splitLoopPR n (pairN Z w) p)))) (by
        -- The projections are the existing unary PR functions.
        change QF (fun n => at1 wordTermPR w =
          at2 termAppendPR (at2 termRepeatPR (at1 first (at3 splitLoopPR n (pairN Z w) p)) p)
            (at1 wordTermPR (at1 second (at3 splitLoopPR n (pairN Z w) p))))
        pra_matrix) ?_ ?_ n
  · rw [splitLoopZero,fstPair,sndPair,termRepeatZero,termAppendZeroLeft]
  · intro k ih
    rw [splitLoopSucc]
    let s := at3 splitLoopPR k (pairN Z w) p
    change _=at2 termAppendPR (at2 termRepeatPR (Packed.F (at2 PackedWords.splitStepPR p s)) p)
      (at1 wordTermPR (Packed.G (at2 PackedWords.splitStepPR p s)))
    change at1 wordTermPR w=at2 termAppendPR (at2 termRepeatPR (Packed.F s) p) (at1 wordTermPR (Packed.G s)) at ih
    let c := Packed.F s
    let v := Packed.G s
    have e : s=pairN c v := (decodePair _).symm
    rw [e,fstPair,sndPair] at ih
    rw [e]
    rcases splitWord v with hz|⟨a,u,hu⟩
    · rw [hz,splitStepZero,fstPair,sndPair]
      rw [hz] at ih; exact ih
    · rw [hu,splitStepCons]
      by_cases h : a=p
      · subst a
        rw [ite_eq_left rfl,fstPair,sndPair]
        rw [hu,wordTermCons] at ih
        rw [← repeatAppendOne,appendOneValue,termAppendAssoc,singletonAppend]
        exact ih
      · rw [ite_eq_right h,fstPair,sndPair]
        rw [hu] at ih; exact ih

theorem splitDecomposition (p w : M) :
    let s := at2 PackedWords.splitPR p w
    at1 wordTermPR w=at2 termAppendPR (at2 termRepeatPR (Packed.F s) p) (at1 wordTermPR (Packed.G s)) := by
  have h := splitInvariant p w w
  unfold at2 PackedWords.splitPR
  simp only [threeE,pairE,Equations.proj,push0,push1,Equations.zero]
  exact h

theorem splitStopped (p w : M) :
    let v := Packed.G (at2 PackedWords.splitPR p w)
    v=Z ∨ head v≠p := by
  have h := measureEnough splitLift splitMeasurePR splitDecrease (pairN p (pairN Z w))
  rw [splitMeasureValue,splitValue,splitLiftValue] at h
  have e := congrArg Packed.G h
  rw [sndPair,sndPair] at e
  let s := at2 PackedWords.splitPR p w
  let n := Packed.F s
  let v := Packed.G s
  change at2 PackedWords.splitStepPR p s=s at e
  have es : s=pairN n v := (decodePair _).symm
  change v=Z ∨ head v≠p
  rcases splitWord v with hz|⟨a,u,hu⟩
  · exact .inl hz
  · rw [hu,headCons]
    right
    intro hp
    rw [es,hu,splitStepCons,ite_eq_left hp] at e
    have h' := congrArg Packed.F e
    rw [fstPair,fstPair] at h'
    have hl : n<ₚ n := by unfold LTh; rw [h']; exact leR _
    exact notLT _ hl

theorem termSplitValue (p t : M) :
    let s := at2 PackedWords.splitPR p (at1 lettersPR t)
    at2 termSplitPR p t=pairN (Packed.F s) (at1 wordTermPR (Packed.G s)) := by
  unfold at2 termSplitPR
  simp only [pairE,oneE,fE,gE,twoE,Equations.proj,push0,push1]
  rfl

theorem termSplitDecomp (p t : M) :
    let s := at2 termSplitPR p t
    t=at2 termAppendPR (at2 termRepeatPR (Packed.F s) p) (Packed.G s) := by
  have h := splitDecomposition p (at1 lettersPR t)
  dsimp only at h
  rw [wordTermLettersModel] at h
  rw [termSplitValue]
  dsimp only
  rw [fstPair,sndPair]
  exact h

theorem termSplitStopped (p t : M) :
    let v := Packed.G (at2 termSplitPR p t)
    v=Z ∨ at1 principalHeadPR v≠p := by
  have h := splitStopped p (at1 lettersPR t)
  dsimp only at h
  rw [termSplitValue]
  dsimp only
  rw [sndPair]
  rcases h with e|h
  · rw [e,wordTermZero]; exact .inl rfl
  · right
    unfold at1 principalHeadPR
    rw [headE,oneE,Equations.proj]
    change head (at1 lettersPR (at1 wordTermPR _))≠p
    rw [lettersWordTermModel]
    exact h


private def legalSuffixCheck : PR 2 :=
  let u : PR 2 := .proj 0
  let v : PR 2 := .proj 1
  let yes := inc (.zero : PR 2)
  eqIf (one legalPR (two termAppendPR u v)) yes (eqIf (one legalPR v) yes yes .zero) yes

private theorem legalSuffixExact (u v : M) :
    at2 legalSuffixCheck u v=Aperture.PRA.O ↔
      (at1 legalPR (at2 termAppendPR u v)=Aperture.PRA.O → at1 legalPR v=Aperture.PRA.O) := by
  unfold at2 legalSuffixCheck
  simp only [eqIfE',oneE,twoE,Equations.proj,push0,push1,incE,Equations.zero]
  change (if at1 legalPR (at2 termAppendPR u v)=Aperture.PRA.O then
    (if at1 legalPR v=Aperture.PRA.O then Aperture.PRA.O else Z) else Aperture.PRA.O)=Aperture.PRA.O ↔ _
  split <;> rename_i h
  · split <;> rename_i e
    · exact iff_of_true rfl (fun _=>e)
    · exact iff_of_false (fun z=>Equations.nz _ z.symm) (fun z=>e (z h))
  · exact iff_of_true rfl (fun z=>False.elim (h z))

theorem legalAppendSuffix (u v : M) (h : at1 legalPR (at2 termAppendPR u v)=Aperture.PRA.O) :
    at1 legalPR v=Aperture.PRA.O := by
  apply (legalSuffixExact u v).mp _ h
  apply strongBool legalSuffixCheck v
  intro x ih
  apply (legalSuffixExact x v).mpr
  intro h
  rcases splitNode x with rfl|⟨j,a,s,rfl⟩
  · rwa [termAppendZeroLeft] at h
  rw [termAppendNode] at h
  have hne : at1 legalPR (node j a (at2 termAppendPR s v))≠Z := fun e=>Equations.nz _ (h.symm.trans e)
  have ⟨_,hs,_⟩ := legalChildren _ _ _ hne
  exact (legalSuffixExact s v).mp (ih s (nodeTailLT _ _ _)) ((legalBool _).resolve_left hs)

theorem legalRepeatedHead (p n j a t : M) (hn : n≠Z)
    (h : at1 legalPR (at2 termAppendPR (at2 termRepeatPR n p) (node j a t))=Aperture.PRA.O) :
    pairN j a=p ∨ at2 principalComparePR (pairN j a) p=Aperture.PRA.O := by
  refine Model.induction (fun n => n≠Z →
    at1 legalPR (at2 termAppendPR (at2 termRepeatPR n p) (node j a t))=Aperture.PRA.O →
      pairN j a=p ∨ at2 principalComparePR (pairN j a) p=Aperture.PRA.O)
    (by unfold node; pra_matrix) ?_ ?_ n hn h
  · intro hn; exact False.elim (hn rfl)
  · intro k ih _ h
    rw [termRepeatSucc,termAppendNode] at h
    have hn' : at1 legalPR (node (Packed.F p) (Packed.G p)
      (at2 termAppendPR (at2 termRepeatPR k p) (node j a t)))≠Z :=
      fun e=>Equations.nz _ (h.symm.trans e)
    have ⟨ha,hs,ho⟩ := legalChildren _ _ _ hn'
    by_cases hk : k=Z
    · rw [legalNodeM,ite_eq_right ha,ite_eq_right hs,ite_eq_right ho,hk,termRepeatZero,termAppendZeroLeft] at h
      have hl := nextHeadLe _ _ _ _ _ h
      rwa [decodePair] at hl
    · exact ih hk ((legalBool _).resolve_left hs)

theorem extLEBoundModel (p u z : M) (h : at3 extLEPR p u z=Aperture.PRA.O) :
    let s := at2 termDropPR (at1 termLengthPR u) z
    at2 termAppendPR u s=z ∧ (s≠Z → at1 principalHeadPR s=p ∨ at2 principalComparePR (at1 principalHeadPR s) p=Aperture.PRA.O) := by
  rw [extLEValue] at h
  dsimp only at h ⊢
  let s := at2 termDropPR (at1 termLengthPR u) z
  change (if at2 termAppendPR u s=z then
    if s=Z then Aperture.PRA.O else if at1 principalHeadPR s=p then Aperture.PRA.O else at2 principalComparePR (at1 principalHeadPR s) p
    else Z)=Aperture.PRA.O at h
  by_cases he : at2 termAppendPR u s=z
  · refine ⟨he,?_⟩
    intro hn
    rw [ite_eq_left he,ite_eq_right hn] at h
    by_cases hp : at1 principalHeadPR s=p
    · exact .inl hp
    · rw [ite_eq_right hp] at h
      exact .inr h
  · rw [ite_eq_right he] at h
    exact False.elim (Equations.nz _ h.symm)

theorem splitSuffixValue (u a z : M) :
    at3 splitSuffixPR u a z=at2 termSplitPR a (at2 termDropPR (at1 termLengthPR u) z) := by
  unfold at3 splitSuffixPR
  simp only [twoE,oneE,Equations.proj,push0,push1,push2]

theorem splitCountValue (u a z : M) :
    at3 splitCountPR u a z=Packed.F (at3 splitSuffixPR u a z) := by
  unfold at3 splitCountPR
  simp only [oneE,fE,threeE,Equations.proj,push0,push1,push2]
  rfl

theorem splitRestValue (u a z : M) :
    at3 splitRestPR u a z=Packed.G (at3 splitSuffixPR u a z) := by
  unfold at3 splitRestPR
  simp only [oneE,gE,threeE,Equations.proj,push0,push1,push2]
  rfl

theorem splitPrefixValue (u a z : M) :
    at3 splitPrefixPR u a z=at3 repeatPrefixPR u a (at3 splitCountPR u a z) := by
  unfold at3 splitPrefixPR
  simp only [threeE,Equations.proj,push0,push1,push2]
  rfl

theorem splitHeadValue (u a z : M) :
    at3 splitHeadPR u a z=at1 principalHeadPR (at3 splitRestPR u a z) := by
  unfold at3 splitHeadPR
  simp only [oneE,threeE,Equations.proj,push0,push1,push2]
  rfl

theorem splitTailValue (u a z : M) :
    at3 splitTailPR u a z=at2 termDropPR Aperture.PRA.O (at3 splitRestPR u a z) := by
  unfold at3 splitTailPR
  simp only [twoE,threeE,incE,Equations.zero,Equations.proj,push0,push1,push2]
  rfl

theorem splitBoundWitnessM (u a z : M) (hl : at1 legalPR z=Aperture.PRA.O)
    (hb : at3 extLEPR a u z=Aperture.PRA.O) :
    let n := at3 splitCountPR u a z
    let v := at3 splitPrefixPR u a z
    let b := at3 splitHeadPR u a z
    let t := at3 splitTailPR u a z
    at3 repeatPrefixPR u a n=v ∧ at2 prefixPR v z=Aperture.PRA.O ∧
      (z=v ∨ (at2 principalComparePR b a=Aperture.PRA.O ∧ at3 prefixExtensionPR v b t=z)) := by
  have ⟨he,hs⟩ := extLEBoundModel a u z hb
  let s := at2 termDropPR (at1 termLengthPR u) z
  let n := Packed.F (at2 termSplitPR a s)
  let w := Packed.G (at2 termSplitPR a s)
  let v := at3 repeatPrefixPR u a n
  change at2 termAppendPR u s=z at he
  change (s≠Z → at1 principalHeadPR s=a ∨ at2 principalComparePR (at1 principalHeadPR s) a=Aperture.PRA.O) at hs
  have hd : s=at2 termAppendPR (at2 termRepeatPR n a) w := termSplitDecomp _ _
  have hf : w=Z ∨ at1 principalHeadPR w≠a := termSplitStopped _ _
  have hzw : at2 termAppendPR v w=z := by
    dsimp only [v]
    rw [repeatPrefixValue,termAppendAssoc,←hd,he]
  simp only [splitPrefixValue,splitHeadValue,splitTailValue,splitCountValue,splitRestValue,splitSuffixValue]
  change _ ∧ at2 prefixPR v z=Aperture.PRA.O ∧
    (z=v ∨ (at2 principalComparePR (at1 principalHeadPR w) a=Aperture.PRA.O ∧
      at3 prefixExtensionPR v (at1 principalHeadPR w) (at2 termDropPR Aperture.PRA.O w)=z))
  refine ⟨True.intro,?_,?_⟩
  · rw [←hzw] at ⊢
    exact prefixAppend _ _
  rcases hf with e|hne
  · left; rw [e,termAppendZeroRight] at hzw; exact hzw.symm
  rcases splitNode w with e|⟨j,b,t,e⟩
  · left; rw [e,termAppendZeroRight] at hzw; exact hzw.symm
  right
  have hp : pairN j b≠a := by rw [e,principalHeadNode] at hne; exact hne
  rw [e,principalHeadNode,termDropOneNode,prefixExtensionValue,singletonAppend,fstPair,sndPair]
  refine ⟨?_,?_⟩
  · by_cases hn : n=Z
    · rw [hn,termRepeatZero,termAppendZeroLeft] at hd
      have hsw : s≠Z := by rw [hd,e]; exact Equations.nz _
      have h' := hs hsw
      rw [hd,e,principalHeadNode] at h'
      exact h'.resolve_left hp
    · have hls : at1 legalPR s=Aperture.PRA.O := legalAppendSuffix _ _ (he ▸ hl)
      rw [hd,e] at hls
      have h' := legalRepeatedHead a n j b t hn hls
      exact h'.resolve_left hp
  · rw [e] at hzw
    exact hzw

#print axioms splitBoundWitnessM
#print axioms termSplitDecomp
#print axioms termSplitStopped
end ParameterFreeReaders.Buchholz.PRAModel
