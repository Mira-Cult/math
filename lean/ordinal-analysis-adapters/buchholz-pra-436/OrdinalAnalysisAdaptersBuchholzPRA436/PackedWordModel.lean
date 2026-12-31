import OrdinalAnalysisAdaptersBuchholzPRA436.GeneratorCourse
import ParameterFreeReadersCoding.PackedWordAlgebra

/-! The actual packed word reversal scan in arbitrary PRA models.
Its finite-stack algebra is established by quantifier-free induction. -/
set_option autoImplicit false
namespace ParameterFreeReaders.PackedWords.PRAModel
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
omit [Ops M] [Model M] in
private theorem push0 {n : Nat} (x : M) (v : Fin n→M) : push x v 0=x := rfl
omit [Ops M] [Model M] in
private theorem push1 {n : Nat} (x y : M) (v : Fin n→M) : push x (push y v) 1=y := rfl

theorem reverseStepZero (b : M) :
    at1 reverseAppendStepPR (pairN Z b)=pairN Z b := by
  unfold at1 reverseAppendStepPR
  simp only [chooseE,oneE,fE,Equations.proj,push0,fstPair,condZ]

theorem reverseStepCons (p a b : M) :
    at1 reverseAppendStepPR (pairN (consN p a) b)=pairN a (consN p b) := by
  unfold at1 reverseAppendStepPR
  simp only [chooseE,oneE,fE,gE,Equations.proj,push0,fstPair,sndPair,consN,condS,pairE,incE,tailE,headE]
  change pairN (tail (consN p a)) (consN (head (consN p a)) b)=_
  rw [tailCons,headCons]
  rfl

-- Recursion can also consume its first step rather than its last.
theorem runFirst (step : PR 1) (n s : M) :
    Packed.run step (S n) s=Packed.run step n (at1 step s) := by
  have e := runPlus step Aperture.PRA.O n s
  rw [addComm] at e
  change Packed.run step (n ⊕ₚ S Z) s=Packed.run step n (Packed.run step (S Z) s) at e
  rw [addS,addZ,runS step Z,runZ] at e
  exact e

theorem reverseFirst (n a b : M) :
    Packed.F (Packed.run reverseAppendStepPR n (pairN a b))=drop n a := by
  refine Model.induction (fun n => Packed.F (Packed.run reverseAppendStepPR n (pairN a b))=drop n a) (by pra_matrix) ?_ ?_ n
  · rw [runZ,fstPair,dropZ]
  · intro j ih
    rw [runS,dropS]
    let w := Packed.run reverseAppendStepPR j (pairN a b)
    change Packed.F (at1 reverseAppendStepPR w)=tail (drop j a)
    have h : Packed.F w=drop j a := ih
    have he : w=pairN (Packed.F w) (Packed.G w) := (decodePair w).symm
    rcases splitWord (Packed.F w) with hz|⟨x,v,hv⟩
    · rw [he,hz,reverseStepZero,fstPair,←h,hz,tail,predZ,sndZ]
    · rw [he,hv,reverseStepCons,fstPair,←h,hv,tailCons]

private theorem reverseMeasure (s : M) :
    at1 reverseAppendStepPR s=s ∨
      at1 first (at1 reverseAppendStepPR s)<ₚ at1 first s := by
  have he : s=pairN (Packed.F s) (Packed.G s) := (decodePair s).symm
  rcases splitWord (Packed.F s) with hz|⟨x,t,ht⟩
  · left
    conv => lhs; rw [he,hz,reverseStepZero]
    rw [←hz,decodePair]
  · right
    change Packed.F (at1 reverseAppendStepPR s)<ₚ Packed.F s
    conv => lhs; rw [he,ht,reverseStepCons,fstPair]
    rw [ht]
    exact leSucc (sndSmall x t)

theorem reversePad (a b n : M) (h : a≤ₚ n) :
    Packed.run reverseAppendStepPR n (pairN a b)=Packed.run reverseAppendStepPR a (pairN a b) := by
  have hh : at1 first (pairN a b)=a := fstPair a b
  have h' : at1 first (pairN a b)≤ₚ n := by rw [hh]; exact h
  simpa only [hh] using
    (measurePad reverseAppendStepPR first reverseMeasure (pairN a b) n h')

theorem reverseValue (a b : M) : at2 reverseAppendPR a b=
    Packed.G (Packed.run reverseAppendStepPR a (pairN a b)) := by
  unfold at2 reverseAppendPR
  simp only [oneE,gE,twoE,pairE,Equations.proj,push0,push1,iterE]

theorem reverseValueWidth (a b : M) :
    at2 reverseAppendPR a b=Packed.G (Packed.run reverseAppendStepPR (Rows.width a) (pairN a b)) := by
  rw [reverseValue]
  have h : Packed.F (Packed.run reverseAppendStepPR (Rows.width a) (pairN a b))=Z := by
    rw [reverseFirst,widthEnd]
  have he : at1 reverseAppendStepPR (Packed.run reverseAppendStepPR (Rows.width a) (pairN a b))=
      Packed.run reverseAppendStepPR (Rows.width a) (pairN a b) := by
    have e := (decodePair (Packed.run reverseAppendStepPR (Rows.width a) (pairN a b))).symm
    rw [h] at e
    exact e ▸ reverseStepZero _
  rw [pad rfl he (widthLe a)]

theorem reverseZero (b : M) : at2 reverseAppendPR Z b=b := by
  rw [reverseValue,runZ,sndPair]

theorem reverseCons (p a b : M) :
    at2 reverseAppendPR (consN p a) b=at2 reverseAppendPR a (consN p b) := by
  rw [reverseValueWidth,reverseValueWidth,widthCons,runFirst,reverseStepCons]


/-- Quantifier-free induction with changing auxiliary parameters: a
failed Boolean obligation is transported along a concrete measure-decreasing
PR step until that step freezes. No induction over an external decoded word. -/
theorem descendingTest (step μ good : PR 1)
    (decreases : ∀ s : M, at1 step s=s ∨ at1 μ (at1 step s)<ₚ at1 μ s)
    (fixed : ∀ s : M, at1 step s=s → at1 good s=Aperture.PRA.O)
    (stepBack : ∀ s : M, at1 good (at1 step s)=Aperture.PRA.O → at1 good s=Aperture.PRA.O)
    (s : M) : at1 good s=Aperture.PRA.O := by
  apply Classical.byContradiction
  intro h
  have fail : ∀ n : M, at1 good (Packed.run step n s)≠Aperture.PRA.O := by
    refine Model.induction (fun n => at1 good (Packed.run step n s)≠Aperture.PRA.O)
      (by unfold Packed.run; pra_matrix) ?_ ?_
    · rw [runZ]; exact h
    · intro n ih
      rw [runS]
      exact fun e=>ih (stepBack _ e)
  exact fail _ (fixed _ (measureEnough step μ decreases s))


def revLawCheck : PR 1 :=
  let x := first
  let b := one first second
  let y := one second second
  let left := two reverseAppendPR (two reverseAppendPR x b) y
  let right := two reverseAppendPR b (two appendPR x y)
  eqIf left right (inc .zero) .zero

theorem appendValue (a b : M) :
    at2 appendPR a b=at2 reverseAppendPR (at2 reverseAppendPR a Z) b := by
  unfold at2 appendPR
  simp only [twoE,Equations.proj,push0,push1,Equations.zero]
  rfl

private theorem revLawExact (x b y : M) :
    at1 revLawCheck (pairN x (pairN b y))=Aperture.PRA.O ↔
      at2 reverseAppendPR (at2 reverseAppendPR x b) y =
        at2 reverseAppendPR b (at2 appendPR x y) := by
  unfold at1 revLawCheck
  rw [eqIfE']
  simp only [twoE,oneE,fE,gE,incE,Equations.zero]
  -- Unary first and second are opaque until expressed as projections.
  change (if at2 reverseAppendPR (at2 reverseAppendPR (Packed.F (pairN x (pairN b y)))
    (Packed.F (Packed.G (pairN x (pairN b y))))) (Packed.G (Packed.G (pairN x (pairN b y)))) =
    at2 reverseAppendPR (Packed.F (Packed.G (pairN x (pairN b y))))
      (at2 appendPR (Packed.F (pairN x (pairN b y))) (Packed.G (Packed.G (pairN x (pairN b y)))))
      then Aperture.PRA.O else Z)=Aperture.PRA.O ↔ _
  simp only [fstPair,sndPair]
  split <;> rename_i h
  · exact iff_of_true rfl h
  · exact iff_of_false (fun e=>Equations.nz _ e.symm) h

private def revLawStep : PR 1 :=
  let x := first
  let b := one first second
  let y := one second second
  let p := hd x
  let t := tl x
  let next₁ := pair t (pair (inc (pair p b)) y)
  let next₂ := pair t (pair (inc (pair p .zero)) y)
  chooseZero x (.proj 0) (chooseZero (one revLawCheck next₁) next₁ next₂)

private theorem revLawStepZero (b y : M) :
    at1 revLawStep (pairN Z (pairN b y))=pairN Z (pairN b y) := by
  unfold at1 revLawStep
  rw [chooseE]
  change cond (Packed.F (pairN Z (pairN b y))) _ _=_
  rw [fstPair,condZ,Equations.proj]
  rfl

private theorem revLawStepCons (p x b y : M) :
    at1 revLawStep (pairN (consN p x) (pairN b y))=
      if at1 revLawCheck (pairN x (pairN (consN p b) y))=Z
      then pairN x (pairN (consN p b) y)
      else pairN x (pairN (consN p Z) y) := by
  unfold at1 revLawStep
  simp only [chooseE,oneE,pairE,incE,headE,tailE,Equations.proj,push0,fE,gE,Equations.zero]
  change cond (Packed.F (pairN (consN p x) (pairN b y))) _ _=_
  rw [fstPair]
  have nz : consN p x≠Z := Equations.nz _
  rw [condNZ nz]
  change cond (at1 revLawCheck (pairN (tail (Packed.F (pairN (consN p x) (pairN b y))))
    (pairN (consN (head (Packed.F (pairN (consN p x) (pairN b y)))) (Packed.F (Packed.G (pairN (consN p x) (pairN b y)))))
      (Packed.G (Packed.G (pairN (consN p x) (pairN b y)))))))
    (pairN (tail (Packed.F (pairN (consN p x) (pairN b y)))) (pairN
      (consN (head (Packed.F (pairN (consN p x) (pairN b y)))) (Packed.F (Packed.G (pairN (consN p x) (pairN b y)))))
      (Packed.G (Packed.G (pairN (consN p x) (pairN b y))))))
    (pairN (tail (Packed.F (pairN (consN p x) (pairN b y)))) (pairN
      (consN (head (Packed.F (pairN (consN p x) (pairN b y)))) Z)
      (Packed.G (Packed.G (pairN (consN p x) (pairN b y))))))=_
  simp only [fstPair,sndPair,tailCons,headCons]
  change _=(if at1 revLawCheck (pairN x (pairN (consN p b) y))=Z
    then pairN x (pairN (consN p b) y) else pairN x (pairN (consN p Z) y))

  by_cases h : at1 revLawCheck (pairN x (pairN (consN p b) y))=Z
  · rw [h,condZ,ite_eq_left rfl]
  · rw [condNZ h,ite_eq_right h]


private theorem revLawBool (x b y : M) :
    at1 revLawCheck (pairN x (pairN b y))=Z ∨
    at1 revLawCheck (pairN x (pairN b y))=Aperture.PRA.O := by
  unfold at1 revLawCheck
  rw [eqIfE']
  split
  · right; rw [incE,Equations.zero]; rfl
  · left; rw [Equations.zero]

private theorem splitParams (s : M) : ∃ x b y : M, s=pairN x (pairN b y) := by
  refine ⟨Packed.F s,Packed.F (Packed.G s),Packed.G (Packed.G s),?_⟩
  rw [decodePair,decodePair]

private theorem revLawDecreases (s : M) : at1 revLawStep s=s ∨
    at1 first (at1 revLawStep s)<ₚ at1 first s := by
  obtain ⟨x,b,y,rfl⟩ := splitParams s
  rcases splitWord x with rfl|⟨p,t,rfl⟩
  · exact .inl (revLawStepZero b y)
  right
  change Packed.F (at1 revLawStep (pairN (consN p t) (pairN b y)))<ₚ Packed.F (pairN (consN p t) (pairN b y))
  rw [revLawStepCons,fstPair]
  split <;> rw [fstPair] <;> exact leSucc (sndSmall p t)

private theorem revLawFixed (s : M) (h : at1 revLawStep s=s) : at1 revLawCheck s=Aperture.PRA.O := by
  obtain ⟨x,b,y,rfl⟩ := splitParams s
  rcases splitWord x with rfl|⟨p,t,rfl⟩
  · apply (revLawExact _ _ _).mpr
    rw [reverseZero,appendValue,reverseZero,reverseZero]
  · rw [revLawStepCons] at h
    have he := congrArg Packed.F h
    rw [fstPair] at he
    have ht : t=consN p t := by
      split at he <;> rw [fstPair] at he <;> exact he
    have hn : t<ₚ consN p t := leSucc (sndSmall p t)
    rw [← ht] at hn
    exact False.elim (notLT _ hn)

private theorem revLawBack (s : M) (h : at1 revLawCheck (at1 revLawStep s)=Aperture.PRA.O) :
    at1 revLawCheck s=Aperture.PRA.O := by
  obtain ⟨x,b,y,rfl⟩ := splitParams s
  rcases splitWord x with rfl|⟨p,t,rfl⟩
  · rw [revLawStepZero] at h; exact h
  rw [revLawStepCons] at h
  by_cases h1 : at1 revLawCheck (pairN t (pairN (consN p b) y))=Z
  · rw [ite_eq_left h1,h1] at h
    exact False.elim (Equations.nz _ h.symm)
  · rw [ite_eq_right h1] at h
    have e1 := (revLawExact t (consN p b) y).mp ((revLawBool _ _ _).resolve_left h1)
    have e2 := (revLawExact t (consN p Z) y).mp h
    apply (revLawExact (consN p t) b y).mpr
    rw [reverseCons,e1,reverseCons,appendValue (consN p t) y,reverseCons,e2,reverseCons,reverseZero]

theorem reverseAppendLaw (x b y : M) :
    at2 reverseAppendPR (at2 reverseAppendPR x b) y =
      at2 reverseAppendPR b (at2 appendPR x y) :=
  (revLawExact x b y).mp
    (descendingTest revLawStep first revLawCheck revLawDecreases revLawFixed revLawBack _)

theorem appendZeroLeft (y : M) : at2 appendPR Z y=y := by
  rw [appendValue,reverseZero,reverseZero]

theorem appendCons (p x y : M) :
    at2 appendPR (consN p x) y=consN p (at2 appendPR x y) := by
  rw [appendValue,reverseCons,reverseAppendLaw,reverseCons,reverseZero]

theorem reverseInvolutive (x : M) : at2 appendPR x Z=x := by
  -- Use the same descent engine for the single changing prefix.
  -- This follows by strong Boolean induction on the first packed word.
  let ck : PR 1 := eqIf (two appendPR (.proj 0) .zero) (.proj 0) (inc .zero) .zero
  have ex (z : M) : at1 ck z=Aperture.PRA.O ↔ at2 appendPR z Z=z := by
    unfold at1 ck
    rw [eqIfE']
    simp only [twoE,Equations.proj,push0,Equations.zero,incE]
    change (if at2 appendPR z Z=z then Aperture.PRA.O else Z)=Aperture.PRA.O ↔ _
    split <;> rename_i h
    · exact iff_of_true rfl h
    · exact iff_of_false (fun e=>Equations.nz _ e.symm) h
  apply (ex x).mp
  apply strongBool1
  intro z ih
  apply (ex z).mpr
  rcases splitWord z with rfl|⟨p,t,rfl⟩
  · exact appendZeroLeft _
  rw [appendCons,(ex t).mp (ih t (leSucc (sndSmall p t)))]

#print axioms reverseAppendLaw
#print axioms appendCons
#print axioms reverseInvolutive
#print axioms descendingTest
#print axioms reverseCons
#print axioms reverseValueWidth
end ParameterFreeReaders.PackedWords.PRAModel
