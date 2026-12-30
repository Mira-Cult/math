import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.OmegaQuoteRun
namespace Aperture.PRA.Finite.Expr
open Bridge Code
open Exec (flip gapAt linkAt liftAt pin eqv eqvHit eqvMiss less)
open BoolCode
variable {M : Type} [Ops M] [Model M]

/-! The type grammar and the positive-colour mobility condition are
tested together. At a universal binder, every already-bound tag is
mobile; a rigid leaf never forces a read. -/

def colour (x : M) := F (G (head x))
def age (x : M) := G (G (head x))

@[omega_quote] theorem qcolour (a : PR 1) (v : M) :
    at1 (colour a) v = colour (at1 a v) := by simp only [colour,omega_quote]
@[omega_quote] theorem qage (a : PR 1) (v : M) :
    at1 (age a) v = age (at1 a v) := by simp only [age,omega_quote]

theorem colourTag (c i a : M) : colour (tagged c i a) = c := by
  simp only [colour,tagged,tagAt,tagTree,fstPair,sndPair]
theorem ageTag (c i a : M) : age (tagged c i a) = i := by
  simp only [age,tagged,tagAt,tagTree,sndPair]

def mobChild (u : M) := eqv (head (F u)) (tagAt 1 O) O (G u)
def mobBody (x z l r : M) :=
  either (test x (rigid (lo x)))
    (either (both (test x (tagged (colour x) (age x) (lo x)))
        (either (test (colour x) Z) (no (test z Z))))
      (either (both (test x (arrow (lo x) (hi x))) (both l r))
        (both (test x (uni (lo x))) l)))
def mobFinish (u : M) := mobBody (F (F u)) (G (F u)) (F (G u)) (G (G u))
def mobRec : Recursor := ⟨Z,mobChild sym,G sym,mobFinish sym⟩
def mobileN (z x : M) := mobRec.go x (cond z Z O)
def mobile (z x : M) := mobileN z x = O
def valid (x : M) := mobile O x

declare_model_quote qmobile for mobileN [a, b] at v

theorem mobFinishE (u : M) : at1 (mobFinish sym) u = mobFinish u := by
  simp only [mobFinish,mobBody,omega_quote]

theorem mobChildE (u : M) : at1 (mobChild sym) u = mobChild u := by
  simp only [mobChild,omega_quote]

theorem mobBodyE (x z l r : M) : mobBody x z l r = O ↔
    x = rigid (lo x) ∨
    (x = tagged (colour x) (age x) (lo x) ∧ (colour x = Z ∨ z ≠ Z)) ∨
    (x = arrow (lo x) (hi x) ∧ l = O ∧ r = O) ∨
    (x = uni (lo x) ∧ l = O) := by
  simp only [mobBody,either_iff,both_iff,test_iff,no_iff,Ne]

theorem mobZero (z : M) : ¬ mobile z Z := by
  unfold mobile mobileN
  rw [Recursor.leaf,show mobRec.base = Z from rfl,zeroSym]
  exact Ne.symm (Equations.nz _)

theorem mobTree (z t a b : M) : mobile z (tree t a b) ↔
    mobBody (tree t a b) (cond z Z O)
      (mobRec.go a (eqv t (tagAt 1 O) O (cond z Z O))) (mobileN z b) = O := by
  unfold mobile mobileN
  rw [Recursor.fork,show mobRec.join = mobFinish sym from rfl,
    show mobRec.leftEnv = mobChild sym from rfl,show mobRec.rightEnv = G sym from rfl,
    mobFinishE,mobChildE,quoteG,qSym]
  simp only [mobFinish,mobChild,tagTree,fstPair,sndPair]

theorem condZero {z : M} : cond z Z O = Z ↔ z = Z := by
  by_cases e : z = Z
  · rw [e,condZ]
  · rw [← pos e,condS]
    exact iff_of_false (Equations.nz _) (Equations.nz _)

theorem mobileRigid (z a : M) : mobile z (rigid a) := by
  rw [rigid,mobTree,mobBodyE,loTree]
  exact .inl rfl

theorem mobileTagged (z c i a : M) : mobile z (tagged c i a) ↔ c = Z ∨ z ≠ Z := by
  rw [tagged,mobTree,mobBodyE,loTree]
  have cc := colourTag c i a
  have aa := ageTag c i a
  unfold tagged at cc aa
  simp only [cc,aa,rigid,tagged,arrow,uni,treeEq,tagEq,show (4:Nat) ≠ 3 by decide,
    show (4:Nat) ≠ 1 by decide,false_and,false_or,or_false,true_and,eq_self,Ne,condZero]

theorem mobileArrow (z a b : M) : mobile z (arrow a b) ↔ mobile z a ∧ mobile z b := by
  rw [arrow,mobTree,mobBodyE,loTree,hiTree,eqvMiss _ _ arU]
  simp only [rigid,tagged,arrow,uni,treeEq,tagEq,show (1:Nat) ≠ 3 by decide,
    show (1:Nat) ≠ 4 by decide, show (Z:M) ≠ O from Ne.symm (Equations.nz _),
    false_and,false_or,or_false,true_and,eq_self]
  rfl

theorem mobileUni (z a : M) : mobile z (uni a) ↔ valid a := by
  rw [uni,mobTree,mobBodyE,loTree,hiTree,eqvHit _ _ rfl]
  simp only [rigid,tagged,arrow,uni,treeEq,tagEq,show (1:Nat) ≠ 3 by decide,
    show (1:Nat) ≠ 4 by decide, Equations.nz,
    false_and,false_or,true_and,eq_self,valid,mobile,mobileN,O,condS]

theorem mobileSucc (z a : M) : mobile (S z) a ↔ valid a := by
  simp only [valid,mobile,mobileN,O,condS]

theorem mobCases {z x : M} (h : mobile z x) :
    x = rigid (lo x) ∨
    (x = tagged (colour x) (age x) (lo x) ∧ (colour x = Z ∨ z ≠ Z)) ∨
    (x = arrow (lo x) (hi x) ∧ mobile z (lo x) ∧ mobile z (hi x)) ∨
    (x = uni (lo x) ∧ valid (lo x)) := by
  have e : x = rigid (lo x) ∨ x = tagged (colour x) (age x) (lo x) ∨
      x = arrow (lo x) (hi x) ∨ x = uni (lo x) := by
    rcases splitTree x with rfl|⟨t,a,b,rfl⟩
    · exact False.elim (mobZero _ h)
    rw [mobTree,mobBodyE] at h
    exact h.imp_right (Or.imp And.left (Or.imp And.left And.left))
  rcases e with u|u|u|u
  · exact .inl u
  · exact .inr (.inl ⟨u,(mobileTagged ..).mp (u ▸ h)⟩)
  · exact .inr (.inr (.inl ⟨u,(mobileArrow ..).mp (u ▸ h)⟩))
  · exact .inr (.inr (.inr ⟨u,(mobileUni ..).mp (u ▸ h)⟩))

def pass {f g : M → M} (a : Num f) (b : Num g) : Num (fun u => f (g u)) :=
  ⟨one a.code b.code,by
    intro u;unfold at1;rw [oneE]
    change at1 a.code (at1 b.code u) = _
    rw [b.eval,a.eval]⟩

def mobStep (t e : M) := pairN (eqv t (tagAt 1 O) (S (F e)) (F e)) (G e)

def mobStepNum : Num (M:=M) (fun u => F (mobStep (head (F u)) (G u))) :=
  ⟨eqv (head (F sym)) (tagAt 1 O) (S (F (G sym))) (F (G sym)),by
    intro u; simp only [mobStep,fstPair,omega_quote]⟩

theorem byMobile (p : M → M → M → Prop)
    (w : Test (fun u => p (F u) (F (G u)) (G (G u))))
    (a : M → M → M) (ac : Num (fun u => a (F u) (G u)))
    (base : ∀ x z e, p (rigid x) z e)
    (mark : ∀ c i x z e, c = Z ∨ z ≠ Z → p (tagged c i x) z e)
    (arr : ∀ x y z e, mobile z x → mobile z y →
       p x z (a (tagAt 1 Z) e) → p y z (a (tagAt 1 Z) e) → p (arrow x y) z e)
    (all : ∀ x z e, mobile (S z) x → p x (S z) (a (tagAt 1 O) e) → p (uni x) z e)
    {x z : M} (h : mobile z x) (e : M) : p x z e := by
  let H (x t : M) := mobile (F t) x → p x (F t) (G t)
  let A (x t : M) := pairN (F (mobStep (head x) t)) (a (head x) (G t))
  have c : Num (fun u => A (F u) (G u)) := by
    refine Num.pairCode mobStepNum ?_
    have v := pass ac (Num.pairCode (Num.hdN (Num.fst Num.arg)) (Num.snd (Num.snd Num.arg)))
    simpa only [fstPair,sndPair] using v
  have q : ∀ x t, H x t := by
    apply byNodes H (Test.imp (by unfold mobile mobileN;cert_matrix) w) A A c c
    · intro t m;exact False.elim (mobZero _ m)
    · intro t l r e il ir m
      dsimp only [H,A,mobStep] at il ir
      simp only [tagTree,fstPair,sndPair] at il ir
      rcases mobCases m with f|⟨f,k⟩|⟨f,m₁,m₂⟩|⟨f,k⟩
      · rw [f];exact base _ _ _
      · rw [f];exact mark _ _ _ _ _ k
      · have tt := (treeEq.mp f).1
        simp only [tt,eqvMiss _ _ arU] at il ir
        rw [loTree] at m₁
        rw [hiTree] at m₂
        rw [f,loTree,hiTree];exact arr _ _ _ _ m₁ m₂ (il m₁) (ir m₂)
      · have tt := (treeEq.mp f).1
        simp only [tt,eqvHit _ _ rfl] at il
        rw [f,loTree]
        rw [loTree] at k
        have hh := (mobileSucc (F e) l).mpr k
        exact all _ _ _ hh (il hh)
  have j := q x (pairN z e)
  simp only [H,fstPair,sndPair] at j
  exact j h

#print axioms mobCases
#print axioms byMobile
end Aperture.PRA.Finite.Expr
