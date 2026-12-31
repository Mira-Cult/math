import OrdinalAnalysisAdaptersBuchholzPRA436.PackedWordModel

/-! Exact native-term/packed-word conversion, interpreted in arbitrary
PRA models. The scan proof uses the actual decreasing code measure. -/
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.PRAModel
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open PackedWords.PRAModel (runFirst descendingTest reverseZero reverseCons appendValue reverseAppendLaw appendCons reverseInvolutive)
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
omit [Ops M] [Model M] in
private theorem push0 {n : Nat} (x : M) (v : Fin n→M) : push x v 0=x := rfl
omit [Ops M] [Model M] in
private theorem push1 {n : Nat} (x y : M) (v : Fin n→M) : push x (push y v) 1=y := rfl

/-- Finishing a primitive recursive descent is invariant under taking
one of its actual steps. -/
theorem finishStep (step μ : PR 1)
    (h : ∀ s : M, at1 step s=s ∨ at1 μ (at1 step s)<ₚ at1 μ s)
    (s : M) :
    Packed.run step (at1 μ s) s=Packed.run step (at1 μ (at1 step s)) (at1 step s) := by
  rcases h s with hf|hl
  · rw [hf]
  · have hn : at1 μ s≠Z := fun e=>noSuccZ _ (e ▸ hl)
    conv => lhs; rw [← pos hn,PackedWords.PRAModel.runFirst]
    rw [←pos hn] at hl
    exact measurePad step μ h _ _ (lePred hl)

def collectToPR : PR 2 :=
  one second (two (iterate collectLettersStepPR) (.proj 0) (pair (.proj 0) (.proj 1)))

theorem collectStepZero (w : M) :
    at1 collectLettersStepPR (pairN Z w)=pairN Z w := by
  unfold at1 collectLettersStepPR
  simp only [chooseE,oneE,fE,Equations.proj,push0,fstPair,condZ]

theorem collectStepNode (j a t w : M) :
    at1 collectLettersStepPR (pairN (node j a t) w)=pairN t (consN (pairN j a) w) := by
  unfold at1 collectLettersStepPR
  simp only [chooseE,oneE,fE,gE,Equations.proj,push0,fstPair,sndPair,node,condS,pairE,incE,predE,predS]
  rfl

private theorem collectMeasure (s : M) :
    at1 collectLettersStepPR s=s ∨ at1 first (at1 collectLettersStepPR s)<ₚ at1 first s := by
  have he : s=pairN (Packed.F s) (Packed.G s) := (decodePair s).symm
  rcases splitNode (Packed.F s) with hz|⟨j,a,t,ht⟩
  · left; conv => lhs; rw [he,hz,collectStepZero]
    rw [←hz,decodePair]
  · right
    change Packed.F (at1 collectLettersStepPR s)<ₚ Packed.F s
    conv => lhs; rw [he,ht,collectStepNode,fstPair]
    rw [ht]; exact nodeTailLT _ _ _

theorem collectToValue (t w : M) :
    at2 collectToPR t w=Packed.G (Packed.run collectLettersStepPR t (pairN t w)) := by
  unfold at2 collectToPR
  simp only [oneE,gE,twoE,pairE,Equations.proj,push0,push1,iterE]

theorem collectToZero (w : M) : at2 collectToPR Z w=w := by
  rw [collectToValue,runZ,sndPair]

theorem collectToNode (j a t w : M) :
    at2 collectToPR (node j a t) w=at2 collectToPR t (consN (pairN j a) w) := by
  rw [collectToValue,collectToValue]
  have h := finishStep collectLettersStepPR first collectMeasure (pairN (node j a t) w)
  rw [collectStepNode] at h
  change Packed.run collectLettersStepPR (Packed.F (pairN (node j a t) w)) (pairN (node j a t) w)=
    Packed.run collectLettersStepPR (Packed.F (pairN t (consN (pairN j a) w))) (pairN t (consN (pairN j a) w)) at h
  rw [fstPair,fstPair] at h
  rw [h]

theorem lettersValue (t : M) :
    at1 lettersPR t=at2 PackedWords.reverseAppendPR (at2 collectToPR t Z) Z := by
  unfold at1 lettersPR collectLettersPR
  simp only [twoE,oneE,Equations.proj,push0,Equations.zero]
  rw [collectToValue]
  congr 1
  unfold at1
  simp only [oneE,gE,twoE,pairE,Equations.proj,push0,Equations.zero,iterE]

theorem lettersZero : at1 lettersPR (Z:M)=Z := by
  rw [lettersValue,collectToZero,reverseZero]

def collectLawCheck : PR 1 :=
  let x := first
  let b := one first second
  let y := one second second
  let left := two PackedWords.reverseAppendPR (two collectToPR x b) y
  let right := two PackedWords.reverseAppendPR b (two PackedWords.reverseAppendPR (two collectToPR x .zero) y)
  eqIf left right (inc .zero) .zero

private theorem collectLawExact (x b y : M) :
    at1 collectLawCheck (pairN x (pairN b y))=Aperture.PRA.O ↔
      at2 PackedWords.reverseAppendPR (at2 collectToPR x b) y =
        at2 PackedWords.reverseAppendPR b (at2 PackedWords.reverseAppendPR (at2 collectToPR x Z) y) := by
  unfold at1 collectLawCheck
  rw [eqIfE']
  simp only [twoE,oneE,fE,gE,incE,Equations.zero]
  -- Unary first and second are opaque until expressed as projections.
  change (if at2 PackedWords.reverseAppendPR (at2 collectToPR (Packed.F (pairN x (pairN b y)))
    (Packed.F (Packed.G (pairN x (pairN b y))))) (Packed.G (Packed.G (pairN x (pairN b y)))) =
    at2 PackedWords.reverseAppendPR (Packed.F (Packed.G (pairN x (pairN b y))))
      (at2 PackedWords.reverseAppendPR (at2 collectToPR (Packed.F (pairN x (pairN b y))) Z) (Packed.G (Packed.G (pairN x (pairN b y)))))
      then Aperture.PRA.O else Z)=Aperture.PRA.O ↔ _
  simp only [fstPair,sndPair]
  split <;> rename_i h
  · exact iff_of_true rfl h
  · exact iff_of_false (fun e=>Equations.nz _ e.symm) h

private def collectLawStep : PR 1 :=
  let x := first
  let b := one first second
  let y := one second second
  let p := pair (one first (one pred x)) (one first (one second (one pred x)))
  let t := one second (one second (one pred x))
  let next₁ := pair t (pair (inc (pair p b)) y)
  let next₂ := pair t (pair (inc (pair p .zero)) y)
  chooseZero x (.proj 0) (chooseZero (one collectLawCheck next₁) next₁ next₂)

private theorem collectLawStepZero (b y : M) :
    at1 collectLawStep (pairN Z (pairN b y))=pairN Z (pairN b y) := by
  unfold at1 collectLawStep
  rw [chooseE]
  change cond (Packed.F (pairN Z (pairN b y))) _ _=_
  rw [fstPair,condZ,Equations.proj]
  rfl

private theorem collectLawStepNode (j a x b y : M) :
    at1 collectLawStep (pairN (node j a x) (pairN b y))=
      if at1 collectLawCheck (pairN x (pairN (consN (pairN j a) b) y))=Z
      then pairN x (pairN (consN (pairN j a) b) y)
      else pairN x (pairN (consN (pairN j a) Z) y) := by
  unfold at1 collectLawStep
  rw [chooseE]
  change cond (Packed.F (pairN (node j a x) (pairN b y))) _ _=_
  rw [fstPair]
  have nz : node j a x≠Z := Equations.nz _
  rw [condNZ nz]
  rw [chooseE]
  simp only [oneE,pairE,incE,Equations.zero]
  let s := pairN (node j a x) (pairN b y)
  let p := pairN (Packed.F (P (Packed.F s))) (Packed.F (Packed.G (P (Packed.F s))))
  let z := Packed.G (Packed.G (P (Packed.F s)))
  let b' := Packed.F (Packed.G s)
  let y' := Packed.G (Packed.G s)
  change Aperture.PRA.cond (at1 collectLawCheck (pairN z (pairN (consN p b') y')))
    (pairN z (pairN (consN p b') y')) (pairN z (pairN (consN p Z) y'))=_
  simp only [s,p,z,b',y',fstPair,sndPair,node,predS]
  change _=(if at1 collectLawCheck (pairN x (pairN (consN (pairN j a) b) y))=Z
    then pairN x (pairN (consN (pairN j a) b) y) else pairN x (pairN (consN (pairN j a) Z) y))
  by_cases h : at1 collectLawCheck (pairN x (pairN (consN (pairN j a) b) y))=Z
  · rw [h,condZ,ite_eq_left rfl]
  · rw [condNZ h,ite_eq_right h]

private theorem collectLawBool (x b y : M) :
    at1 collectLawCheck (pairN x (pairN b y))=Z ∨
    at1 collectLawCheck (pairN x (pairN b y))=Aperture.PRA.O := by
  unfold at1 collectLawCheck
  rw [eqIfE']
  split
  · right; rw [incE,Equations.zero]; rfl
  · left; rw [Equations.zero]

private theorem splitParams (s : M) : ∃ x b y : M, s=pairN x (pairN b y) := by
  refine ⟨Packed.F s,Packed.F (Packed.G s),Packed.G (Packed.G s),?_⟩
  rw [decodePair,decodePair]

private theorem collectLawDecreases (s : M) : at1 collectLawStep s=s ∨
    at1 first (at1 collectLawStep s)<ₚ at1 first s := by
  obtain ⟨x,b,y,rfl⟩ := splitParams s
  rcases splitNode x with rfl|⟨j,a,t,rfl⟩
  · exact .inl (collectLawStepZero b y)
  right
  change Packed.F (at1 collectLawStep (pairN (node j a t) (pairN b y)))<ₚ Packed.F (pairN (node j a t) (pairN b y))
  rw [collectLawStepNode,fstPair]
  split <;> rw [fstPair] <;> exact nodeTailLT _ _ _

private theorem collectLawFixed (s : M) (h : at1 collectLawStep s=s) : at1 collectLawCheck s=Aperture.PRA.O := by
  obtain ⟨x,b,y,rfl⟩ := splitParams s
  rcases splitNode x with rfl|⟨j,a,t,rfl⟩
  · apply (collectLawExact _ _ _).mpr
    rw [collectToZero,collectToZero,reverseZero]
  · rw [collectLawStepNode] at h
    have he := congrArg Packed.F h
    rw [fstPair] at he
    have ht : t=node j a t := by
      split at he <;> rw [fstPair] at he <;> exact he
    have hn : t<ₚ node j a t := nodeTailLT _ _ _
    rw [← ht] at hn
    exact False.elim (notLT _ hn)

private theorem collectLawBack (s : M) (h : at1 collectLawCheck (at1 collectLawStep s)=Aperture.PRA.O) :
    at1 collectLawCheck s=Aperture.PRA.O := by
  obtain ⟨x,b,y,rfl⟩ := splitParams s
  rcases splitNode x with rfl|⟨j,a,t,rfl⟩
  · rw [collectLawStepZero] at h; exact h
  rw [collectLawStepNode] at h
  by_cases h1 : at1 collectLawCheck (pairN t (pairN (consN (pairN j a) b) y))=Z
  · rw [ite_eq_left h1,h1] at h
    exact False.elim (Equations.nz _ h.symm)
  · rw [ite_eq_right h1] at h
    have e1 := (collectLawExact t (consN (pairN j a) b) y).mp ((collectLawBool _ _ _).resolve_left h1)
    have e2 := (collectLawExact t (consN (pairN j a) Z) y).mp h
    apply (collectLawExact (node j a t) b y).mpr
    rw [collectToNode,e1,reverseCons,collectToNode,e2,reverseCons,reverseZero]

theorem collectReverseLaw (x b y : M) :
    at2 PackedWords.reverseAppendPR (at2 collectToPR x b) y =
      at2 PackedWords.reverseAppendPR b (at2 PackedWords.reverseAppendPR (at2 collectToPR x Z) y) :=
  (collectLawExact x b y).mp
    (descendingTest collectLawStep first collectLawCheck collectLawDecreases collectLawFixed collectLawBack _)


theorem lettersNode (j a t : M) :
    at1 lettersPR (node j a t)=consN (pairN j a) (at1 lettersPR t) := by
  rw [lettersValue,lettersValue,collectToNode,collectReverseLaw,reverseCons,reverseZero]


def buildToPR : PR 2 :=
  one second (two (iterate buildTermStepPR) (.proj 0) (pair (.proj 0) (.proj 1)))

theorem buildStepZero (t : M) :
    at1 buildTermStepPR (pairN Z t)=pairN Z t := by
  unfold at1 buildTermStepPR
  simp only [chooseE,oneE,fE,Equations.proj,push0,fstPair,condZ]

theorem buildStepCons (p w t : M) :
    at1 buildTermStepPR (pairN (consN p w) t)=pairN w (node (Packed.F p) (Packed.G p) t) := by
  unfold at1 buildTermStepPR
  simp only [chooseE,oneE,fE,gE,Equations.proj,push0,fstPair,sndPair,consN,condS,pairE,incE,predE,predS]
  rfl

private theorem buildMeasure (s : M) :
    at1 buildTermStepPR s=s ∨ at1 first (at1 buildTermStepPR s)<ₚ at1 first s := by
  have he : s=pairN (Packed.F s) (Packed.G s) := (decodePair s).symm
  rcases splitWord (Packed.F s) with hz|⟨p,t,ht⟩
  · left; conv => lhs; rw [he,hz,buildStepZero]
    rw [←hz,decodePair]
  · right
    change Packed.F (at1 buildTermStepPR s)<ₚ Packed.F s
    conv => lhs; rw [he,ht,buildStepCons,fstPair]
    rw [ht]; exact leSucc (sndSmall p t)

theorem buildToValue (w t : M) :
    at2 buildToPR w t=Packed.G (Packed.run buildTermStepPR w (pairN w t)) := by
  unfold at2 buildToPR
  simp only [oneE,gE,twoE,pairE,Equations.proj,push0,push1,iterE]

theorem buildToZero (t : M) : at2 buildToPR Z t=t := by
  rw [buildToValue,runZ,sndPair]

theorem buildToCons (p w t : M) :
    at2 buildToPR (consN p w) t=at2 buildToPR w (node (Packed.F p) (Packed.G p) t) := by
  rw [buildToValue,buildToValue]
  have h := finishStep buildTermStepPR first buildMeasure (pairN (consN p w) t)
  rw [buildStepCons] at h
  change Packed.run buildTermStepPR (Packed.F (pairN (consN p w) t)) (pairN (consN p w) t)=
    Packed.run buildTermStepPR (Packed.F (pairN w (node (Packed.F p) (Packed.G p) t))) (pairN w (node (Packed.F p) (Packed.G p) t)) at h
  rw [fstPair,fstPair] at h
  rw [h]

private def buildLawCheck : PR 1 :=
  let w := first
  let t := second
  eqIf (one lettersPR (two buildToPR w t))
    (two PackedWords.reverseAppendPR w (one lettersPR t)) (inc .zero) .zero

private theorem buildLawExact (w t : M) :
    at1 buildLawCheck (pairN w t)=Aperture.PRA.O ↔
      at1 lettersPR (at2 buildToPR w t)=at2 PackedWords.reverseAppendPR w (at1 lettersPR t) := by
  unfold at1 buildLawCheck
  rw [eqIfE']
  simp only [oneE,twoE,incE,Equations.zero]
  change (if at1 lettersPR (at2 buildToPR (Packed.F (pairN w t)) (Packed.G (pairN w t)))=
    at2 PackedWords.reverseAppendPR (Packed.F (pairN w t)) (at1 lettersPR (Packed.G (pairN w t)))
    then Aperture.PRA.O else Z)=Aperture.PRA.O ↔ _
  simp only [fstPair,sndPair]
  split <;> rename_i h
  · exact iff_of_true rfl h
  · exact iff_of_false (fun e=>Equations.nz _ e.symm) h

private theorem buildLawFixed (s : M) (h : at1 buildTermStepPR s=s) :
    at1 buildLawCheck s=Aperture.PRA.O := by
  have hs : s=pairN (Packed.F s) (Packed.G s) := (decodePair s).symm
  let w := Packed.F s
  let t := Packed.G s
  change s=pairN w t at hs
  rw [hs] at h ⊢
  rcases splitWord w with hz|⟨p,u,hu⟩
  · rw [hz]
    exact (buildLawExact _ _).mpr (by rw [buildToZero,reverseZero])
  · rw [hu,buildStepCons] at h
    have e := congrArg Packed.F h
    rw [fstPair,fstPair] at e
    have p : u<ₚ consN p u := leSucc (sndSmall _ _)
    rw [← e] at p
    exact False.elim (notLT _ p)

private theorem buildLawBack (s : M) (h : at1 buildLawCheck (at1 buildTermStepPR s)=Aperture.PRA.O) :
    at1 buildLawCheck s=Aperture.PRA.O := by
  have hs : s=pairN (Packed.F s) (Packed.G s) := (decodePair s).symm
  let w := Packed.F s
  let t := Packed.G s
  change s=pairN w t at hs
  rw [hs] at h ⊢
  rcases splitWord w with hz|⟨p,u,hu⟩
  · rw [hz,buildStepZero] at h
    rw [hz]; exact h
  · rw [hu,buildStepCons] at h
    rw [hu]
    apply (buildLawExact _ _).mpr
    rw [buildToCons,(buildLawExact _ _).mp h,lettersNode,decodePair,reverseCons]

theorem buildLetters (w t : M) :
    at1 lettersPR (at2 buildToPR w t)=at2 PackedWords.reverseAppendPR w (at1 lettersPR t) :=
  (buildLawExact w t).mp
    (descendingTest buildTermStepPR first buildLawCheck buildMeasure buildLawFixed buildLawBack _)

theorem wordTermValue (w : M) :
    at1 wordTermPR w=at2 buildToPR (at2 PackedWords.reverseAppendPR w Z) Z := by
  unfold at1 wordTermPR
  simp only [oneE,twoE,Equations.proj,Equations.zero]
  let x := at2 PackedWords.reverseAppendPR w Z
  change at1 buildTermPR x=at2 buildToPR x Z
  rw [buildToValue]
  unfold at1 buildTermPR
  simp only [oneE,gE,twoE,pairE,Equations.proj,push0,Equations.zero,iterE]

theorem lettersWordTermModel (w : M) : at1 lettersPR (at1 wordTermPR w)=w := by
  rw [wordTermValue,buildLetters,lettersZero,←appendValue,reverseInvolutive]

private def lettersInjCheck : PR 1 :=
  let s := first
  let t := second
  let yes := inc (.zero : PR 1)
  eqIf (one lettersPR s) (one lettersPR t) (eqIf s t yes .zero) yes

private theorem lettersInjExact (s t : M) :
    at1 lettersInjCheck (pairN s t)=Aperture.PRA.O ↔
      (at1 lettersPR s=at1 lettersPR t → s=t) := by
  unfold at1 lettersInjCheck
  rw [eqIfE',eqIfE']
  simp only [oneE,incE,Equations.zero]
  change (if at1 lettersPR (Packed.F (pairN s t))=at1 lettersPR (Packed.G (pairN s t)) then
    (if Packed.F (pairN s t)=Packed.G (pairN s t) then Aperture.PRA.O else Z)
    else Aperture.PRA.O)=Aperture.PRA.O ↔ _
  simp only [fstPair,sndPair]
  split <;> rename_i h
  · split <;> rename_i e
    · exact iff_of_true rfl (fun _=>e)
    · exact iff_of_false (fun z=>Equations.nz _ z.symm) (fun z=>e (z h))
  · exact iff_of_true rfl (fun z=>False.elim (h z))

theorem lettersInjective (s t : M) (h : at1 lettersPR s=at1 lettersPR t) : s=t := by
  have all : ∀ w : M, at1 lettersInjCheck w=Aperture.PRA.O := by
    apply strongBool1
    intro w ih
    let s := Packed.F w
    let t := Packed.G w
    have e : pairN s t=w := decodePair _
    rw [←e]
    apply (lettersInjExact s t).mpr
    intro h
    rcases splitNode s with hs|⟨i,a,x,hs⟩
    · rcases splitNode t with ht|⟨j,b,y,ht⟩
      · rw [hs,ht]
      · rw [hs,ht,lettersZero,lettersNode] at h
        exact False.elim (Equations.nz _ h.symm)
    rcases splitNode t with ht|⟨j,b,y,ht⟩
    · rw [hs,ht,lettersNode,lettersZero] at h
      exact False.elim (Equations.nz _ h)
    rw [hs,ht,lettersNode,lettersNode] at h
    have hp : pairN i a=pairN j b := by
      have h' := congrArg head h
      rwa [headCons,headCons] at h'
    have hv : at1 lettersPR x=at1 lettersPR y := by
      have h' := congrArg tail h
      rwa [tailCons,tailCons] at h'
    have hb := pairStrict (hs.symm ▸ nodeTailLT i a x) (ht.symm ▸ nodeTailLT j b y)
    rw [e] at hb
    have he := (lettersInjExact x y).mp (ih _ hb) hv
    have ei := congrArg Packed.F hp
    have ea := congrArg Packed.G hp
    rw [fstPair,fstPair] at ei
    rw [sndPair,sndPair] at ea
    rw [hs,ht,ei,ea,he]
  exact (lettersInjExact s t).mp (all _) h

theorem wordTermLettersModel (t : M) : at1 wordTermPR (at1 lettersPR t)=t :=
  lettersInjective _ _ (lettersWordTermModel _)

#print axioms lettersWordTermModel
#print axioms wordTermLettersModel
#print axioms collectReverseLaw
#print axioms lettersNode
#print axioms finishStep
#print axioms collectToNode
end ParameterFreeReaders.Buchholz.PRAModel
