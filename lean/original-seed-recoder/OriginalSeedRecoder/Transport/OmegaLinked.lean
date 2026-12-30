import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.OmegaAge
import OriginalSeedRecoder.Arithmetic.PRAAtoms
import OriginalSeedRecoder.Transport.ZeroSelect
namespace Aperture.PRA.Finite.Expr
open Bridge Code
open Exec (flip gapAt linkAt liftAt pin eqv eqvHit eqvMiss less)
open BoolCode
variable {M : Type} [Ops M] [Model M]

/-! Movement between two endpoints checks the numeric guard in
*both* directions. A positive colour protects the newest argument
of the preceding colour. -/

def linkedN (m r c i j : M) :=
  both (both (test (linkAt r c m i) (S j))
      (either (test c Z) (test (linkAt r (P c) m Z) O)))
    (both (test (linkAt (flip r) c m j) (S i))
      (either (test c Z) (test (linkAt (flip r) (P c) m Z) O)))

def linked (m r c i j : M) := linkedN m r c i j = O

declare_model_quote qlinkedN for linkedN [m, r, c, i, j] at v

theorem linkedIff {m r c i j : M} : linked m r c i j ↔
    Exec.Linked m r c i j ∧ Exec.Linked m (flip r) c j i := by
  simp only [linked,linkedN,both_iff,either_iff,test_iff,Exec.Linked]

theorem linkedToGuard {m r c i j : M} (e : linked m r c i j) : Exec.Linked m r c i j :=
  (linkedIff.mp e).1

theorem flipZero : flip Z = (O : M) := condZ ..
theorem flipSucc (x : M) : flip (S x) = Z := condS ..
theorem flipOne : flip O = (Z : M) := flipSucc _

theorem linkFF (r c m i : M) : linkAt (flip (flip r)) c m i = linkAt r c m i := by
  by_cases e : r = Z
  · rw [e,flipZero,flipOne]
  · rw [← pos e,flipSucc,flipZero]
    simp only [linkAt,O,condS]

theorem linkedFlip {m r c i j : M} (e : linked m r c i j) : linked m (flip r) c j i := by
  obtain ⟨a,b⟩ := linkedIff.mp e
  refine linkedIff.mpr ⟨b,?_⟩
  simpa only [Exec.Linked,linkFF] using a

theorem getHere (k w : M) : Exec.getAt (consN k w) Z = k := by
  rw [Exec.getAt,runZ,headCons]

theorem getLater (k w i : M) : Exec.getAt (consN k w) (S i) = Exec.getAt w i := by
  have r : S i = O ⊕ₚ i := by rw [O,addSucc,addZero]
  unfold Exec.getAt
  rw [r,runPlus,O,runS,runZ]
  have e : at1 tails (consN k w) = w := by
    unfold at1 tails; rw [tailE,Equations.proj]
    change tail (consN k w) = w
    rw [tailCons]
  rw [e]

theorem underHere (r c m : M) : linkAt r c (liftAt Z m) Z = O := by
  simp only [linkAt,liftAt,fstPair,sndPair,getHere,condZ,Exec.small (leSucc (leZ _))]
  rfl

theorem lessBoth (i j x y : M) : less (S i) (S j) x y = less i j x y := by
  rw [less,subSS];rfl

theorem underLater (r c m i : M) :
    linkAt r c (liftAt Z m) (S i) =
      cond (linkAt r c m i) Z (S (linkAt r c m i)) := by
  simp only [linkAt,liftAt,fstPair,sndPair,getLater,lessBoth,addSucc]
  rcases Exec.leOrLt (F m) i with h|h
  · rw [Exec.large h,Exec.large h]
    rcases casesZS r with h|⟨u,h⟩
    · rw [h,condZ,condZ,condS]
    · rw [h,condS,condS]
      rcases Exec.leOrLt (F m ⊕ₚ F (G m)) i with s|s
      · rw [Exec.large s,Exec.large s,condS,ltDiff (leSucc (leTrans (leParts' ..) s)),subSS]
      · rw [Exec.small s,Exec.small s,condZ]
  · rw [Exec.small h,Exec.small h]
    rcases casesZS (Exec.getAt (G (G m)) i) with u|⟨v,u⟩
    · rw [u,condZ,condZ,condS]
    · rw [u,condS,condS]
      by_cases h : S v = S c
      · rw [eqvHit _ _ h,eqvHit _ _ h,condS]
      · rw [eqvMiss _ _ h,eqvMiss _ _ h,condZ]

theorem underSuccess {r c m i j : M} (h : linkAt r c m i = S j) :
    linkAt r c (liftAt Z m) (S i) = S (S j) := by rw [underLater,h,condS]

theorem byDrop (p : M → M → M → Prop)
    (w : Test (fun u => p (F u) (F (G u)) (G (G u))))
    (base : ∀ i e, p Z i e) (early : ∀ z e, p (S z) Z e)
    (step : ∀ z i e, p z i e → p (S z) (S i) e) (z i e : M) : p z i e := by
  let f := pairN (P (F sym)) (pairN (P (F (G sym))) (G (G sym)))
  have q : ∀ u : M, at1 w.code u = O := by
    apply treeInduction first w.code [f]
    intro u ih
    rw [w.eval]
    rcases casesZS (F u) with a|⟨j,a⟩
    · rw [a];exact base ..
    rcases casesZS (F (G u)) with b|⟨k,b⟩
    · rw [a,b];exact early ..
    rw [a,b]
    have t := ih f (by simp)
    simp only [f,omega_quote,fE,w.eval,fstPair,sndPair,a,b,predS] at t
    exact step _ _ _ (t (leR _))
  have h := (w.eval _).mp (q (pairN z (pairN i e)))
  simpa only [fstPair,sndPair] using h

def idUnder (z : M) := run (Graded.Code.liftCode (constant 0) (.proj 0)) z (Exec.shift Z)

theorem idZero : idUnder (Z:M) = Exec.shift Z := runZ ..
theorem idSucc (z : M) : idUnder (S z) = liftAt Z (idUnder z) := by
  rw [idUnder,runS];unfold at1;rw [Exec.liftAtE,constE,Equations.proj];rfl

@[omega_quote] theorem qidUnder (a : PR 1) (u : M) :
    at1 (idUnder a) u = idUnder (at1 a u) := by simp only [idUnder,omega_quote]

theorem linkIdUnder (z i r c : M) : linkAt r c (idUnder z) i = S i := by
  have w : Test (M:=M) (fun u => linkAt (F (G (G u))) (G (G (G u))) (idUnder (F u))
      (F (G u)) = S (F (G u))) :=
    ⟨test (linkAt (F (G (G sym))) (G (G (G sym))) (idUnder (F sym))
      (F (G sym))) (S (F (G sym))),by intro u;simp only [omega_quote,test_iff]⟩
  have h := byDrop (fun k a e => linkAt (F e) (G e) (idUnder k) a = S a) w
    (by
      intro a e
      rw [idZero]
      simp only [linkAt,Exec.shift,fstPair,sndPair,Exec.large (leZ _),addZ,subZ]
      rcases casesZS (F e) with h|⟨j,h⟩
      · rw [h,condZ]
      · rw [h,condS]) (by intro k e;rw [idSucc,underHere];rfl)
    (by intro k a e ih;rw [idSucc,underSuccess ih]) z i (pairN r c)
  simpa only [fstPair,sndPair] using h

theorem linkedIdentity (z r c i : M) : linked (idUnder z) r c i i := by
  rw [linkedIff]
  exact ⟨⟨linkIdUnder ..,.inr (linkIdUnder ..)⟩,⟨linkIdUnder ..,.inr (linkIdUnder ..)⟩⟩

theorem laterZero (i : M) : later Z i = S i := Exec.large (leZ i) ..
theorem laterNow (z : M) : later (S z) Z = Z := Exec.small (leSucc (leZ z)) ..
theorem laterBoth (z i : M) : later (S z) (S i) = S (later z i) := by
  unfold later;rw [lessBoth]
  rcases Exec.leOrLt z i with h|h
  · rw [Exec.large h,Exec.large h]
  · rw [Exec.small h,Exec.small h]

theorem linkGap (z i c : M) :
    linkAt Z c (gapAt z) i = S (later z i) ∧ linkAt O c (gapAt z) (later z i) = S i := by
  refine byDrop (fun k a e =>
      linkAt Z e (gapAt k) a = S (later k a) ∧ linkAt O e (gapAt k) (later k a) = S a)
    ⟨both (test (linkAt Z (G (G sym)) (gapAt (F sym)) (F (G sym)))
        (S (later (F sym) (F (G sym)))))
      (test (linkAt O (G (G sym)) (gapAt (F sym)) (later (F sym) (F (G sym))))
        (S (F (G sym)))),by intro u;simp only [later,omega_quote,both_iff,test_iff]⟩ ?_ ?_ ?_ z i c
  · intro a e
    rw [Exec.gapZ,laterZero]
    simp only [linkAt,Exec.shift,fstPair,sndPair,Exec.large (leZ _),O,condZ,condS,addS,addZ,
      Exec.large (leSucc (leZ _)),subSS,subZ,and_self]
  · intro k e
    rw [Exec.gapS,laterNow,underHere,underHere]
    exact ⟨rfl,rfl⟩
  · intro k a e ih
    rw [Exec.gapS,laterBoth,underSuccess ih.1,underSuccess ih.2]
    exact ⟨rfl,rfl⟩

theorem linkedGap (z c i : M) (h : c = Z ∨ z ≠ Z) : linked (gapAt z) Z c i (later z i) := by
  rw [linkedIff,flipZero]
  obtain ⟨a,b⟩ := linkGap z i c
  rcases h with f|f
  · exact ⟨⟨a,.inl f⟩,⟨b,.inl f⟩⟩
  · refine ⟨⟨a,.inr ?_⟩,⟨b,.inr ?_⟩⟩ <;> rw [← pos f,Exec.gapS,underHere]

#print axioms linkedIdentity
#print axioms linkedGap

#print axioms linkedFlip
#print axioms underSuccess
end Aperture.PRA.Finite.Expr
