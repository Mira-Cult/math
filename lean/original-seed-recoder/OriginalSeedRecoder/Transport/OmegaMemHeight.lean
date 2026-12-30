import OriginalSeedRecoder.Transport.OmegaMem
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

/-! Two independent inductions: one for shape and height, another for
hereditary substitution. No bound on the size of labels is inferred
from the height of the visible type. -/

theorem byMem (p : M → M → M → M → Prop)
    (w : Test (fun u => p (F u) (F (G u)) (F (G (G u))) (G (G (G u)))))
    (d : M → M) (dd : Num d)
    (start : ∀ x f a, p Z x f a)
    (step : ∀ t x f a,
      p t fresh (over t (over (S t) x)) (d a) →
      p t fresh (over t fresh) (d a) → p (S t) x f a)
    (s x f a : M) : p s x f a := by
  let L (t e : M) := pairN fresh (pairN (over t (over (S t) (F e))) (d (G (G e))))
  let R (t e : M) := pairN fresh (pairN (over t fresh) (d (G (G e))))
  let l : Num (fun u => L (F u) (G u)) :=
    ⟨pairN fresh (pairN (over (F sym) (over (S (F sym)) (F (G sym)))) (at1 dd.code (G (G (G sym))))),
      by intro u;simp only [L,omega_quote,dd.eval]⟩
  let r : Num (fun u => R (F u) (G u)) :=
    ⟨pairN fresh (pairN (over (F sym) fresh) (at1 dd.code (G (G (G sym))))),
      by intro u;simp only [R,omega_quote,dd.eval]⟩
  have h := bySort (fun t e => p t (F e) (F (G e)) (G (G e))) w L R l r
    (fun _ => start ..) (by
      intro t e
      simp only [L,R,fstPair,sndPair]
      exact step _ _ _ _) s (pairN x (pairN f a))
  simpa only [fstPair,sndPair] using h

theorem mHZero : mH (M:=M) Z = lit 2 := by rw [mH,prodZero];rfl
theorem eHZero : eH (M:=M) Z = lit 2 := condZ ..
theorem eHSucc (t : M) : eH (S t) = S (S (S (S (S (mH t))))) := by
  rw [eH,condS,prodSucc,mH];simp only [lit,addS,addZ]
theorem mHSucc (t : M) : mH (S t) = S (S (eH (S t))) := by rw [mH,eH,condS]
theorem qHBig (t x : M) : qH t (S (S (S x))) = S (S (S (S x))) := by
  rcases casesZS t with rfl|⟨t,rfl⟩
  · rw [qH,condZ,supRight (x:=lit 3) (leSucc (leSucc (leSucc (leZ x))))]
  · rw [qH,condS]
theorem eqMin (t : M) : lit 2 ≤ₚ eH (S t) := by
  rw [eHSucc];exact leSucc (leSucc (leZ _))

def shapeN (s x f : M) :=
  BoolCode.both (mobileN O (mem s x f)) (BoolCode.test (height (mem s x f)) (mH s))

theorem shapeMem (s x f : M) : valid (mem s x f) ∧ height (mem s x f) = mH s := by
  refine byMem (fun t x f _ => valid (mem t x f) ∧ height (mem t x f) = mH t)
    ⟨shapeN (F sym) (F (G sym)) (F (G (G sym))),?_⟩ id Num.arg ?_ ?_ s x f Z
  · intro u;simp only [shapeN,omega_quote,BoolCode.both_iff,BoolCode.test_iff,valid,mobile]
  · intro x f a;rw [memZero,mHZero,hDouble (vAtom ..),hAtom]
    exact ⟨vDouble (vAtom ..),rfl⟩
  · intro t x f a u v
    have k := vQuant t (vEquiv u.1 v.1)
    rw [memSucc,eqSucc]
    refine ⟨vUni (vArr k (vDouble (vAtom ..))),?_⟩
    rw [heightUni,hArr k (vDouble (vAtom ..)),hQuant,hEquiv u.1 v.1,u.2,v.2,supSame,
      qHBig,hDouble (vAtom ..),hAtom,← eHSucc,supLeft (y:=S (S Z)) (eqMin t),mHSucc]

theorem vMem (s x f : M) : valid (mem s x f) := (shapeMem s x f).1
theorem hMem (s x f : M) : height (mem s x f) = mH s := (shapeMem s x f).2

theorem vEqt (x y : M) : valid (eqt x y) := mobileRigid ..
theorem hEqt (x y : M) : height (eqt x y) = Z := heightRigid ..

theorem vEqual (s x y : M) : valid (equal s x y) := by
  rcases casesZS s with rfl|⟨t,rfl⟩
  · rw [eqZero];exact vDouble (vEqt ..)
  · rw [eqSucc];exact vQuant _ (vEquiv (vMem ..) (vMem ..))
theorem hEqual (s x y : M) : height (equal s x y) = eH s := by
  rcases casesZS s with rfl|⟨t,rfl⟩
  · rw [eqZero,eHZero,hDouble (vEqt ..),hEqt];rfl
  · rw [eqSucc,hQuant,hEquiv (vMem ..) (vMem ..),hMem,hMem,supSame,qHBig,eHSucc]

#print axioms vMem
#print axioms hMem
#print axioms hEqual
end Aperture.PRA.Finite.View
