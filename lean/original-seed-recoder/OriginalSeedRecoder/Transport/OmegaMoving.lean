import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.OmegaLinked
namespace Aperture.PRA.Finite.Expr
open Bridge Code
open Exec (flip gapAt linkAt liftAt pin eqv eqvHit eqvMiss less)
open BoolCode
variable {M : Type} [Ops M] [Model M]

/-! Numeric movement. Direction is the literal machine bit, and the
cached bound drops exactly once when an arrow or universal is crossed. -/

def mState (h m r y : M) := pairN h (pairN m (pairN r y))
def mLeft (u : M) :=
  let e := G u
  let m := F (G e)
  mState (P (F e)) (eqv (head (F u)) (tagAt 1 O) (liftAt Z m) m)
    (F (G (G e))) (lo (G (G (G e))))
def mRight (u : M) :=
  let e := G u
  mState (P (F e)) (F (G e)) (F (G (G e))) (hi (G (G (G e))))
def mBody (h m r x y l t : M) :=
  either (both (test x (rigid (lo x))) (test y x))
    (either (both (test x (tagged (colour x) (age x) (lo x)))
      (both (test y (tagged (colour x) (age y) (lo x)))
        (linkedN m r (colour x) (age x) (age y))))
      (both (no (test h Z))
        (either (both (test x (arrow (lo x) (hi x)))
          (both (test y (arrow (lo y) (hi y))) (both l t)))
          (both (test x (uni (lo x))) (both (test y (uni (lo y))) l)))))
def mFinish (u : M) :=
  let e := G (F u)
  mBody (F e) (F (G e)) (F (G (G e))) (F (F u)) (G (G (G e))) (F (G u)) (G (G u))
def mRec : Recursor := ⟨Z,mLeft sym,mRight sym,mFinish sym⟩
def movingN (h m r x y : M) := mRec.go x (mState h m r y)
def moving (h m r x y : M) := movingN h m r x y = O

declare_model_quote qmovingN for movingN [h, m, r, x, y] at v unfolding [movingN, mState]

theorem mLeftE (u : M) : at1 (mLeft sym) u = mLeft u := by
  simp only [mLeft,mState,omega_quote]
theorem mRightE (u : M) : at1 (mRight sym) u = mRight u := by
  simp only [mRight,mState,omega_quote]
theorem mFinishE (u : M) : at1 (mFinish sym) u = mFinish u := by
  simp only [mFinish,mBody,omega_quote]

theorem mBodyE (h m r x y a b : M) : mBody h m r x y a b = O ↔
    (x = rigid (lo x) ∧ y = x) ∨
    (x = tagged (colour x) (age x) (lo x) ∧ y = tagged (colour x) (age y) (lo x) ∧
      linked m r (colour x) (age x) (age y)) ∨
    (h ≠ Z ∧ ((x = arrow (lo x) (hi x) ∧ y = arrow (lo y) (hi y) ∧ a = O ∧ b = O) ∨
      (x = uni (lo x) ∧ y = uni (lo y) ∧ a = O))) := by
  simp only [mBody,either_iff,both_iff,test_iff,no_iff,Ne,linked]

theorem movingZero (h m r y : M) : ¬ moving h m r Z y := by
  unfold moving movingN
  rw [Recursor.leaf,show mRec.base = Z from rfl,zeroSym]
  exact Ne.symm (Equations.nz _)

theorem mTree (h m r t a b y : M) : moving h m r (tree t a b) y ↔
    mBody h m r (tree t a b) y
      (movingN (P h) (eqv t (tagAt 1 O) (liftAt Z m) m) r a (lo y))
      (movingN (P h) m r b (hi y)) = O := by
  unfold moving movingN
  rw [Recursor.fork,show mRec.join = mFinish sym from rfl,
    show mRec.leftEnv = mLeft sym from rfl,show mRec.rightEnv = mRight sym from rfl,
    mFinishE,mLeftE,mRightE]
  simp only [mFinish,mState,mLeft,mRight,tagTree,fstPair,sndPair]

theorem movingRigid (h m r a y : M) : moving h m r (rigid a) y ↔ y = rigid a := by
  rw [rigid,mTree,mBodyE,loTree,hiTree]
  simp only [rigid,tagged,arrow,uni,treeEq,tagEq,show (3:Nat) ≠ 1 by decide,
    show (3:Nat) ≠ 4 by decide,false_and,and_false,or_false,true_and,eq_self]

theorem movingTag (h m r c i a y : M) :
    moving h m r (tagged c i a) y ↔ y = tagged c (age y) a ∧ linked m r c i (age y) := by
  rw [tagged,mTree,mBodyE,loTree,hiTree]
  have cc := colourTag c i a
  have aa := ageTag c i a
  unfold tagged at cc aa
  simp only [cc,aa,rigid,tagged,arrow,uni,treeEq,tagEq,show (4:Nat) ≠ 1 by decide,
    show (4:Nat) ≠ 3 by decide,false_and,false_or,and_false,or_false,true_and,eq_self]

theorem movingTagged (h m r c i j a : M) :
    moving h m r (tagged c i a) (tagged c j a) ↔ linked m r c i j := by
  rw [movingTag,ageTag,and_iff_right rfl]

theorem movingArr (h m r a b y : M) : moving h m r (arrow a b) y ↔
    h ≠ Z ∧ y = arrow (lo y) (hi y) ∧ moving (P h) m r a (lo y) ∧
      moving (P h) m r b (hi y) := by
  rw [arrow,mTree,mBodyE,loTree,hiTree,eqvMiss _ _ arU]
  simp only [rigid,tagged,arrow,uni,treeEq,tagEq,show (1:Nat) ≠ 3 by decide,
    show (1:Nat) ≠ 4 by decide, show (Z:M) ≠ O from Ne.symm (Equations.nz _),
    false_and,false_or,or_false,true_and,eq_self,moving]

theorem movingAll (h m r a y : M) : moving h m r (uni a) y ↔
    h ≠ Z ∧ y = uni (lo y) ∧ moving (P h) (liftAt Z m) r a (lo y) := by
  rw [uni,mTree,mBodyE,loTree,hiTree,eqvHit _ _ rfl]
  simp only [rigid,tagged,arrow,uni,treeEq,tagEq,show (1:Nat) ≠ 3 by decide,
    show (1:Nat) ≠ 4 by decide, show (O:M) ≠ Z from Equations.nz _,
    false_and,false_or,true_and,eq_self,moving]

theorem movingArrow (h m r a b c d : M) : moving (S h) m r (arrow a b) (arrow c d) ↔
    moving h m r a c ∧ moving h m r b d := by
  rw [movingArr,arrow,loTree,hiTree,arrow,predS,and_iff_right (Equations.nz _),and_iff_right rfl]

theorem movingUni (h m r a b : M) : moving (S h) m r (uni a) (uni b) ↔
    moving h (liftAt Z m) r a b := by
  rw [movingAll,uni,loTree,uni,predS,and_iff_right (Equations.nz _),and_iff_right rfl]

theorem movingShape {h m r x y : M} (e : moving h m r x y) :
    x = rigid (lo x) ∨ x = tagged (colour x) (age x) (lo x) ∨
      x = arrow (lo x) (hi x) ∨ x = uni (lo x) := by
  rcases splitTree x with u|⟨t,a,b,u⟩
  · rw [u] at e; exact False.elim (movingZero _ _ _ _ e)
  rw [u,mTree,mBodyE] at e
  rw [u]
  exact e.imp And.left (Or.imp And.left (fun u => u.2.imp And.left And.left))

def mEval (p : M → M → M → M → M → M → Prop) (x t : M) :=
  p (F t) (F (G t)) (F (G (G t))) x (F (G (G (G t)))) (G (G (G (G t))))
def mPathL (x t : M) :=
  mState (P (F t)) (eqv (head x) (tagAt 1 O) (liftAt Z (F (G t))) (F (G t)))
    (F (G (G t))) (pairN (lo (F (G (G (G t))))) (changeUp (G (G (G (G t))))))
def mPathR (_x t : M) :=
  mState (P (F t)) (F (G t)) (F (G (G t)))
    (pairN (hi (F (G (G (G t))))) (changeUp (G (G (G (G t))))))

theorem byMove (p : M → M → M → M → M → M → Prop)
    (w : Test (fun u => mEval p (F u) (G u)))
    (base : ∀ h m r a t, p h m r (rigid a) (rigid a) t)
    (tag : ∀ h m r c i j a t, linked m r c i j → p h m r (tagged c i a) (tagged c j a) t)
    (arr : ∀ h m r a b u v t, moving h m r a u → moving h m r b v →
      p h m r a u (changeUp t) → p h m r b v (changeUp t) →
      p (S h) m r (arrow a b) (arrow u v) t)
    (all : ∀ h m r a b t, moving h (liftAt Z m) r a b →
      p h (liftAt Z m) r a b (changeUp t) → p (S h) m r (uni a) (uni b) t)
    {h m r x y : M} (e : moving h m r x y) (t : M) : p h m r x y t := by
  let H (x u : M) := mEval (fun k f b s d _ => moving k f b s d) x u → mEval p x u
  have q : ∀ x u, H x u := by
    apply byNodes H (Test.imp
      ⟨movingN (F (G sym)) (F (G (G sym))) (F (G (G (G sym)))) (F sym) (F (G (G (G (G sym))))),
       by intro u;simp only [mEval,moving,omega_quote]⟩ w) mPathL mPathR
      ⟨mPathL (F sym) (G sym),by intro u;simp only [mPathL,mState,omega_quote]⟩
      ⟨mPathR (F sym) (G sym),by intro u;simp only [mPathR,mState,omega_quote]⟩
    · intro u k;exact False.elim (movingZero _ _ _ _ k)
    intro tag0 a b u il ir j
    dsimp only [H,mEval,mPathL,mPathR,mState] at il ir
    dsimp only [mEval] at j ⊢
    simp only [tagTree,fstPair,sndPair] at il ir
    have v := movingShape j
    simp only [loTree,hiTree] at v
    rcases v with f|f|f|f
    · rw [f,movingRigid] at j
      rw [f,j];exact base ..
    · generalize hx : colour (tree tag0 a b) = c at f
      generalize hy : age (tree tag0 a b) = i at f
      rw [f,movingTag] at j
      rw [f,j.1];exact tag _ _ _ _ _ _ _ _ j.2
    · have tt := (treeEq.mp f).1
      rw [f,movingArr] at j
      rw [tt,eqvMiss _ _ arU] at il
      rw [f,j.2.1,← pos j.1]
      exact arr _ _ _ _ _ _ _ _ j.2.2.1 j.2.2.2 (il j.2.2.1) (ir j.2.2.2)
    · have tt := (treeEq.mp f).1
      rw [f,movingAll] at j
      rw [tt,eqvHit _ _ rfl] at il
      rw [f,j.2.1,← pos j.1]
      exact all _ _ _ _ _ _ j.2.2 (il j.2.2)
  have j := q x (mState h m r (pairN y t))
  simp only [H,mEval,mState,fstPair,sndPair] at j
  exact j e

#print axioms byMove

#print axioms movingArrow
#print axioms movingUni
end Aperture.PRA.Finite.Expr
