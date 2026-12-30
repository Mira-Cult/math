import OriginalSeedRecoder.Transport.OmegaMoving
namespace Aperture.PRA.Finite.Expr
open Bridge Code
open Exec (flip gapAt linkAt liftAt pin eqv eqvHit eqvMiss less)
open BoolCode
variable {M : Type} [Ops M] [Model M]

/-! The elimination and introduction rules consumed by the finite
certificate checker. These are internal arithmetic inductions: none
quantifies over an induction predicate inside the object language. -/

def mGoal (q : M → M → M → M → M → M → M) (u : M) :=
  let t := G u
  q (F t) (F (G t)) (F (G (G t))) (F u) (F (G (G (G t)))) (G (G (G (G t))))

variable {h m r x y z : M}

theorem movingFlip (e : moving h m r x y) : moving h m (Exec.flip r) y x := by
  refine byMove (fun k f b s d _ => moving k f (Exec.flip b) d s)
    ⟨mGoal (fun k f b s d _ => movingN k f (Exec.flip b) d s) sym,
      by intro u;simp only [mGoal,mEval,moving,omega_quote]⟩ ?_ ?_ ?_ ?_ e Z
  · intros;exact (movingRigid ..).mpr rfl
  · intro _ _ _ _ _ _ _ _ l;exact (movingTagged ..).mpr (linkedFlip l)
  · intro _ _ _ _ _ _ _ _ _ _ i j;exact (movingArrow ..).mpr ⟨i,j⟩
  · intro _ _ _ _ _ _ _ i;exact (movingUni ..).mpr i

theorem movingChange (e : moving h m r x y) (t : M) :
    moving h m r (changeAt t x) (changeAt t y) := by
  refine byMove (fun k f b s d u => moving k f b (changeAt u s) (changeAt u d))
    ⟨mGoal (fun k f b s d u => movingN k f b (changeAt u s) (changeAt u d)) sym,
      by intro u;simp only [mGoal,mEval,moving,omega_quote]⟩ ?_ ?_ ?_ ?_ e t
  · intros;rw [changeRigid,movingRigid]
  · intro _ _ _ _ _ _ _ _ l
    simp only [changeTagged,movingTagged]; exact l
  · intro _ _ _ _ _ _ _ _ _ _ i j
    rw [changeArrow,changeArrow,movingArrow]; exact ⟨i,j⟩
  · intro _ _ _ _ _ _ _ i;rw [changeUni,changeUni,movingUni]; exact i

theorem movingPlug (e : moving h m r x y) (i a : M) :
    moving h m r (machine.plug x i a) (machine.plug y i a) := by
  simpa only [changePlug] using movingChange e (plugging i a)

theorem movingShift (e : moving h m r x y) (i a : M) :
    moving h m r (machine.shift x i a) (machine.shift y i a) := by
  simpa only [changeShift] using movingChange e (raising i a)

theorem movingBound (e : moving h m r x y) :
    valid x ∧ height x = height y ∧ height x ≤ₚ h := by
  refine byMove (fun k _ _ s d _ => valid s ∧ height s = height d ∧ height s ≤ₚ k)
    ⟨mGoal (fun k _ _ s d _ => both (mobileN O s)
      (both (test (height s) (height d)) (le (height s) k))) sym,
      by intro u;simp only [mGoal,mEval,valid,mobile,omega_quote,both_iff,test_iff,le_iff]⟩
      ?_ ?_ ?_ ?_ e Z
  · intros;rw [heightRigid];exact ⟨mobileRigid ..,rfl,leZ _⟩
  · intros;rw [heightTagged,heightTagged]
    exact ⟨(mobileTagged ..).mpr (.inr (Equations.nz _)),rfl,leZ _⟩
  · intro _ _ _ _ _ _ _ _ _ _ i j
    rw [heightArrow,heightArrow,← i.2.1,← j.2.1]
    exact ⟨(mobileArrow ..).mpr ⟨i.1,j.1⟩,rfl,leSucc (supLe.mpr ⟨i.2.2,j.2.2⟩)⟩
  · intro _ _ _ _ _ _ _ i
    rw [heightUni,heightUni,← i.2.1]
    exact ⟨(mobileUni ..).mpr i.1,rfl,leSucc i.2.2⟩

theorem movingOutput (e : moving h m r x y) : valid y ∧ height y ≤ₚ h := by
  have a := movingBound (movingFlip e)
  exact ⟨a.1,a.2.2⟩

theorem movingIntoRigid {a : M} (e : moving h m r x (rigid a)) : x = rigid a :=
  (movingRigid ..).mp (movingFlip e)

theorem movingIntoTag {c j a : M} (e : moving h m r x (tagged c j a)) :
    x = tagged c (age x) a ∧ linked m r c (age x) j := by
  have v := (movingTag ..).mp (movingFlip e)
  have k := v.1
  refine ⟨k,?_⟩
  have q : moving h m r (tagged c (age x) a) (tagged c j a) := Eq.mp
    (congrArg (fun t => moving h m r t (tagged c j a)) k) e
  exact (movingTagged ..).mp q

theorem movingContravariant {a b c d : M}
    (e : moving (S h) m r (arrow a b) (arrow c d)) :
    moving h m (Exec.flip r) c a ∧ moving h m r b d := by
  have k := (movingArrow ..).mp e
  exact ⟨movingFlip k.1,k.2⟩

theorem branchBound {a h : M} (e : S a ≤ₚ h) : h = S (P h) ∧ a ≤ₚ P h := by
  have n : h ≠ Z := by intro u;exact noSuccZ _ (u ▸ e)
  have k := pos n
  refine ⟨k.symm,lePred ?_⟩
  rw [k];exact e

theorem movingId {x : M} (v : valid x) (b : height x ≤ₚ h) (r : M) :
    moving h (Exec.shift Z) r x x := by
  have q := byMobile (fun a _ t => height a ≤ₚ F t →
      moving (F t) (idUnder (F (G t))) (G (G t)) a a)
    ⟨either (no (le (height (F sym)) (F (G (G sym)))))
      (movingN (F (G (G sym))) (idUnder (F (G (G (G sym))))) (G (G (G (G sym)))) (F sym) (F sym)),
      by
        intro u
        simp only [omega_quote,either_iff,no_iff,Ne,le_iff,moving]
        constructor
        · intro e h;exact e.resolve_left (by intro f;exact f h)
        · intro e;exact Classical.or_iff_not_imp_left.mpr (fun h => e (Classical.byContradiction h))⟩
    (fun t e => pairN (P (F e)) (pairN (eqv t (tagAt 1 O) (S (F (G e))) (F (G e))) (G (G e))))
    ⟨pairN (P (F (G sym))) (pairN (eqv (F sym) (tagAt 1 O) (S (F (G (G sym))))
      (F (G (G sym)))) (G (G (G sym)))),by intro u;simp only [omega_quote]⟩
    (by intros;exact (movingRigid ..).mpr rfl)
    (by intros;exact (movingTagged ..).mpr (linkedIdentity ..))
    (by
      intro a d k t _ _ i j u
      rw [heightArrow] at u
      have g := branchBound u
      obtain ⟨e,f⟩ := supLe.mp g.2
      simp only [fstPair,sndPair,eqvMiss _ _ arU] at i j
      rw [g.1,movingArrow]
      exact ⟨i e,j f⟩)
    (by
      intro a k t _ i u
      rw [heightUni] at u
      have g := branchBound u
      simp only [fstPair,sndPair,eqvHit _ _ rfl,idSucc] at i
      rw [g.1,movingUni]
      exact i g.2)
    v (pairN h (pairN Z r))
  simp only [fstPair,sndPair,idZero] at q
  exact q b

theorem movingGap {x z : M} (v : mobile z x) (b : height x ≤ₚ h) :
    moving h (gapAt z) Z x (ageShift z x) := by
  have q := byMobile (fun a k j => height a ≤ₚ j → moving j (gapAt k) Z a (ageShift k a))
    ⟨either (no (le (height (F sym)) (G (G sym))))
      (movingN (G (G sym)) (gapAt (F (G sym))) Z (F sym) (ageShift (F (G sym)) (F sym))),
      by
        intro u
        simp only [omega_quote,either_iff,no_iff,Ne,le_iff,moving]
        constructor
        · intro e h;exact e.resolve_left (by intro f;exact f h)
        · intro e;exact Classical.or_iff_not_imp_left.mpr (fun h => e (Classical.byContradiction h))⟩
    (fun _ j => P j) (by cert_matrix)
    (by intros;rw [ageRigid,movingRigid])
    (by intro c i a k j w _;rw [ageTagged,movingTagged];exact linkedGap k c i w)
    (by
      intro a d k j _ _ i l u
      rw [heightArrow] at u
      have g := branchBound u
      obtain ⟨e,f⟩ := supLe.mp g.2
      rw [g.1,ageArrow,movingArrow]
      exact ⟨i e,l f⟩)
    (by
      intro a k j _ i u
      rw [heightUni] at u
      have g := branchBound u
      rw [g.1,ageUni,movingUni,← Exec.gapS]
      exact i g.2)
    v h
  exact q b

#print axioms movingId
#print axioms movingGap

#print axioms movingContravariant
#print axioms movingPlug
#print axioms movingBound
end Aperture.PRA.Finite.Expr
