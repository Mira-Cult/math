import GradedClockArithmetic.CandidateLocal

/-! Model-uniform inverse age transport and fresh-zero lift laws for
the original packed link, without standardness of its fields. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.Physical
open Aperture.PRA Aperture.PRA.Packed Aperture.Graded.ArrowFloor.Arithmetic
open Aperture.Graded.ArrowFloor.Model
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

theorem addCancelLe (x y n : M) : x ⊕ₚ n ≤ₚ y ⊕ₚ n ↔ x ≤ₚ y := by
  unfold LEq
  rw [addComm y n,subAdd,cancelRight]

theorem addCancelLt (x y n : M) : x ⊕ₚ n <ₚ y ⊕ₚ n ↔ x <ₚ y := by
  unfold LTh
  rw [← addSucc,addCancelLe]

def linkFlag (c f i : M) := cond f (S i) (eqv f (S c) (S i) Z)

theorem flagRead (c f i j : M) : linkFlag c f i = S j ↔
    (f = Z ∨ f = S c) ∧ i = j := by
  unfold linkFlag
  by_cases h : f = Z
  · rw [h,condZ]
    constructor
    · intro e
      exact ⟨.inl rfl,Equations.inj _ _ e⟩
    · rintro ⟨_,rfl⟩
      rfl
  · rw [condNZ h]
    by_cases e : f = S c
    · rw [eqvHit _ _ e]
      constructor
      · intro q
        exact ⟨.inr e,Equations.inj _ _ q⟩
      · rintro ⟨_,rfl⟩
        rfl
    · rw [eqvMiss _ _ e]
      exact iff_of_false (fun q => Equations.nz _ q.symm)
        (fun q => q.1.elim h e)

theorem linkFormula (r c depth amount flags i : M) :
    linkAt r c (pairN depth (pairN amount flags)) i =
      less i depth (linkFlag c (getAt flags i) i)
        (cond r (S (i ⊕ₚ amount)) (less i (depth ⊕ₚ amount) Z (S (i ⊖ₚ amount)))) := by
  unfold linkAt linkFlag
  simp only [fstPair,sndPair]

theorem flipZero : flip (Z:M) = O := condZ _ _
theorem flipNonzero {r : M} (h : r ≠ Z) : flip r = Z := condNZ h _ _
theorem oneNonzero : (O:M) ≠ Z := Equations.nz _

/-- A successful age map always has an actual opposite-direction
inverse at the same color, for arbitrary packed model links. -/
theorem linkInverse (r c m i j : M) (h : linkAt r c m i = S j) :
    linkAt (flip r) c m j = S i := by
  let depth := F m
  let amount := F (G m)
  let flags := G (G m)
  have e : m = pairN depth (pairN amount flags) := by dsimp [depth,amount,flags]; rw [decodePair,decodePair]
  rw [e,linkFormula] at h ⊢
  rcases leOrLt depth i with hi|hi
  · rw [large hi] at h
    by_cases dir : r = Z
    · rw [dir,condZ] at h
      have eq : j = i ⊕ₚ amount := (Equations.inj _ _ h).symm
      rw [eq,dir,flipZero,large (leTrans hi (leParts _ _)),condNZ oneNonzero,
        large (leAddRight hi amount),cancelRight]
    · rw [condNZ dir] at h
      rcases leOrLt (depth ⊕ₚ amount) i with high|low
      · rw [large high] at h
        have eq : i ⊖ₚ amount = j := Equations.inj _ _ h
        have ha : amount ≤ₚ i := leTrans (leParts' depth amount) high
        have sum : j ⊕ₚ amount = i := by
          rw [← eq,addComm,invSub _ _ ha]
        have hj : depth ≤ₚ j := (addCancelLe _ _ _).mp (by rw [sum]; exact high)
        rw [large hj,flipNonzero dir,condZ,sum]
      · rw [small low] at h
        exact False.elim (Equations.nz _ h.symm)
  · rw [small hi] at h
    obtain ⟨flag,rfl⟩ := (flagRead _ _ _ _).mp h
    rw [small hi]
    exact (flagRead _ _ _ _).mpr ⟨flag,rfl⟩

/-- The extra slot inserted by lifting a link is mapped to itself at
color zero, regardless of direction and all other fields. -/
theorem liftZero (r m : M) : linkAt r Z (liftAt Z m) Z = O := by
  unfold liftAt
  rw [linkFormula,small (leSucc (leZ _)),getZero]
  exact condZ _ _

/-- Old ages are shifted by exactly one under the fresh-zero lift.
A failed old lookup stays zero. -/
theorem liftAgeAny (r c f m i : M) :
    linkAt r c (liftAt f m) (S i) =
      cond (linkAt r c m i) Z (S (linkAt r c m i)) := by
  let depth := F m
  let amount := F (G m)
  let flags := G (G m)
  have e : m = pairN depth (pairN amount flags) := by dsimp [depth,amount,flags]; rw [decodePair,decodePair]
  rw [e]
  unfold liftAt
  simp only [fstPair,sndPair]
  rw [linkFormula,linkFormula,getSucc]
  rcases leOrLt depth i with hi|hi
  · rw [large hi,large (leSucc hi)]
    by_cases dir : r = Z
    · rw [dir,condZ,condZ,addSucc,condS]
    · rw [condNZ dir,condNZ dir]
      rcases leOrLt (depth ⊕ₚ amount) i with high|low
      · rw [addSucc,large high,large (leSucc high),condS]
        have sa : S i ⊖ₚ amount = S (i ⊖ₚ amount) := by
          have ha := leTrans (leParts' depth amount) high
          have q : i = (i ⊖ₚ amount) ⊕ₚ amount := by rw [addComm,invSub _ _ ha]
          conv => lhs; rw [q,← addSucc,cancelRight]
        rw [sa]
      · rw [addSucc,small low,small (leSucc low),condZ]
  · rw [small hi,small (leSucc hi)]
    unfold linkFlag
    by_cases hf : getAt flags i = Z
    · rw [hf,condZ,condZ,condS]
    · rw [condNZ hf,condNZ hf]
      by_cases he : getAt flags i = S c
      · rw [eqvHit _ _ he,eqvHit _ _ he,condS]
      · rw [eqvMiss _ _ he,eqvMiss _ _ he,condZ]

theorem liftAge (r c m i : M) :
    linkAt r c (liftAt Z m) (S i) =
      cond (linkAt r c m i) Z (S (linkAt r c m i)) := liftAgeAny r c Z m i

/-- Exact color-zero cached summary transport. The raw age itself
may be nonstandard. -/
theorem summaryZero (m r i j v : M) (h : linkAt r Z m i = S j) :
    summaryAt m r (consN Z (pairN i v)) = consN Z (pairN j v) := by
  unfold summaryAt
  simp only [headCons,tailCons,fstPair,sndPair]
  rw [condNZ (show consN Z (pairN i v) ≠ Z from Equations.nz _),h,condS,predS,condZ]

theorem summaryZeroRead (m r w j v : M)
    (h : summaryAt m r w = consN Z (pairN j v)) :
    ∃ i, w = consN Z (pairN i v) ∧ linkAt r Z m i = S j := by
  rcases splitWord w with e|⟨c,p,rfl⟩
  · rw [e,summaryAt,condZ] at h
    exact False.elim (Equations.nz _ h.symm)
  · obtain ⟨i,g,e⟩ : ∃ i g, p = pairN i g := ⟨F p,G p,(decodePair p).symm⟩
    rw [e] at h
    unfold summaryAt at h
    simp only [headCons,tailCons,fstPair,sndPair] at h
    rw [condNZ (show consN c (pairN i g) ≠ Z from Equations.nz _)] at h
    rcases casesZS (linkAt r c m i) with fail|⟨a,good⟩
    · rw [fail,condZ] at h
      exact False.elim (Equations.nz _ h.symm)
    · rw [good,condS,predS] at h
      by_cases hc : c = Z
      · subst c
        rw [condZ] at h
        have ep := congrArg tail h
        rw [tailCons,tailCons] at ep
        have e1 := congrArg F ep
        have e2 := congrArg G ep
        rw [fstPair,fstPair] at e1
        rw [sndPair,sndPair] at e2
        subst a
        subst g
        exact ⟨i,by rw [e],good⟩
      · rw [condNZ hc] at h
        by_cases hx : linkAt r (P c) m Z = O
        · rw [eqvHit _ _ hx] at h
          exact False.elim (hc (by simpa only [headCons] using congrArg head h))
        · rw [eqvMiss _ _ hx] at h
          exact False.elim (Equations.nz _ h.symm)

theorem guardSees (h m r x : M) (i j v : M)
    (map : linkAt r Z m i = S j) (hx : G x = consN Z (pairN i v)) :
    G (guardBox h m r x) = consN Z (pairN j v) := by
  rw [guardBox,frame,sndPair,hx,summaryZero _ _ _ _ _ map]

theorem guardSeesRead (h m r x j v : M)
    (hx : G (guardBox h m r x) = consN Z (pairN j v)) :
    ∃ i, G x = consN Z (pairN i v) ∧ linkAt r Z m i = S j := by
  rw [guardBox,frame,sndPair] at hx
  exact summaryZeroRead _ _ _ _ _ hx

#print axioms guardSees
#print axioms guardSeesRead
#print axioms linkInverse
#print axioms liftZero
#print axioms liftAge
#print axioms liftAgeAny
end Aperture.Graded.Port.Numerical.Physical
