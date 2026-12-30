import OriginalSeedRecoder.Transport.SourcePacket
import OriginalSeedRecoder.Transport.OmegaChangeM
import OriginalSeedRecoder.Transport.OmegaDepth

/-! Source formulas are mobile even before making an assumption about
    an actual emitted term. At higher sorts the positive color is under
    a universal and the payload need only be well-shaped. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]


open View (nArr nNeg nDouble nConj nDisj nEquiv nQuant nNumeral nInterp
  arr neg double conj disj equiv quant numeral atom leaf mem equal
  vNumeral vMem interp interpLeaf interpPair interpNeg interpQuant
  connective quantify Normal)
variable {a b e : M}

theorem botGood : Good (bot : M) :=
  ⟨(View.chNormal _).mp (View.chBot _), mobileRigid ..⟩
theorem tokenGood : Good (token : M) :=
  ⟨(View.chNormal _).mp (by rw [token,changeRigid,View.chNumber]), mobileRigid ..⟩
theorem mArr (x : mobile Z a) (y : mobile Z b) : mobile Z (arr a b) :=
  (mobileArrow ..).mpr ⟨mobileShift x Z O,mobileShift y Z O⟩
theorem mNeg (x : mobile Z a) : mobile Z (neg a) := mArr x botGood.2
theorem mDouble (x : mobile Z a) : mobile Z (double a) := mNeg (mNeg x)
theorem mConj (x : mobile Z a) (y : mobile Z b) : mobile Z (conj a b) :=
  mNeg (mArr x (mNeg y))
theorem mDisj (x : mobile Z a) (y : mobile Z b) : mobile Z (disj a b) :=
  mArr (mNeg x) (mDouble y)
theorem mEquiv (x : mobile Z a) (y : mobile Z b) : mobile Z (equiv a b) :=
  mConj (mArr x y) (mArr y x)
theorem mNum (i : M) : mobile Z (numeral i) := by
  have n := vNumeral i
  unfold valid at n
  unfold numeral at *
  rw [mobileUni] at n ⊢
  exact n
theorem mQuant (s : M) (x : mobile Z a) : mobile Z (quant s a) := by
  by_cases h : s = Z
  · rw [h,View.quantZero,mobileArrow];exact ⟨mNum _,x⟩
  rw [←pos h,View.quantSucc,mobileUni];exact mobileValid x
theorem mMem (s x y : M) : mobile Z (mem s x y) := by
  by_cases h : s = Z
  · rw [h,View.memZero]
    exact mDouble ((mobileTagged ..).mpr (Or.inl rfl))
  have n := vMem s x y
  unfold valid at n
  rw [←pos h,View.memSucc,mobileUni] at n ⊢
  exact n
theorem mEqual (s x y : M) : mobile Z (equal s x y) := by
  by_cases h : s = Z
  · rw [h,View.eqZero];exact mDouble (mobileRigid ..)
  rw [←pos h,View.eqSucc];exact mQuant _ (mEquiv (mMem ..) (mMem ..))

theorem interpMobile (e a : M) : mobile Z (interp e a) := by
  refine Checker.byForm (fun a e => mobile Z (interp e a))
    ⟨mobileN Z (interp (G sym) (F sym)),by intro u;simp only [omega_quote,mobile]⟩
    (fun s e => View.enter e s)
    ⟨View.enter (G sym) (F (G (F sym))),by intro u;simp only [omega_quote]⟩ ?_ ?_ ?_ ?_ a e
  · intro t d e h;rw [interpLeaf h,View.leaf]
    by_cases u : t = Z
    · rw [u,condZ];exact botGood.2
    rw [condNZ u]
    by_cases k : t = O
    · rw [eqvHit _ _ k];exact mEqual ..
    · rw [eqvMiss _ _ k];exact mMem ..
  · intro d e h;rw [interpNeg];exact mNeg h
  · intro t d e l h x y;rw [interpPair l h,connective]
    by_cases g : t = lit 4
    · rw [eqvHit _ _ g];exact mArr x y
    rw [eqvMiss _ _ g]
    by_cases j : t = lit 5
    · rw [eqvHit _ _ j];exact mConj x y
    · rw [eqvMiss _ _ j];exact mDisj x y
  · intro t d e l h;rw [interpQuant l,quantify]
    by_cases j : t = lit 7
    · rw [eqvHit _ _ j];exact mQuant _ h
    · rw [eqvMiss _ _ j];exact mNeg (mQuant _ (mNeg h))

theorem interpGood (n : Normal e) (a : M) : Good (interp e a) :=
  ⟨nInterp n a,interpMobile e a⟩
theorem Good.arr (x : Good a) (y : Good b) : Good (View.arr a b) :=
  ⟨nArr x.1 y.1,mArr x.2 y.2⟩
theorem Good.neg (x : Good a) : Good (View.neg a) := ⟨nNeg x.1,mNeg x.2⟩
theorem Good.double (x : Good a) : Good (View.double a) := ⟨nDouble x.1,mDouble x.2⟩
theorem Good.conj (x : Good a) (y : Good b) : Good (View.conj a b) :=
  ⟨nConj x.1 y.1,mConj x.2 y.2⟩
theorem Good.disj (x : Good a) (y : Good b) : Good (View.disj a b) :=
  ⟨nDisj x.1 y.1,mDisj x.2 y.2⟩
theorem Good.equiv (x : Good a) (y : Good b) : Good (View.equiv a b) :=
  ⟨nEquiv x.1 y.1,mEquiv x.2 y.2⟩
theorem Good.quant (x : Good a) (s : M) : Good (View.quant s a) :=
  ⟨nQuant x.1,mQuant s x.2⟩
theorem Good.numeral (x : machine.normal a) : Good (View.numeral a) :=
  ⟨nNumeral x,mNum a⟩
theorem Good.dep (x : Good a) (y : Good b) : Good (arrow a b) :=
  ⟨(View.chNormal _).mp (by rw [changeArrow,View.chUpRaise,View.chStrong x.1,View.chStrong y.1]),(mobileArrow ..).mpr ⟨x.2,y.2⟩⟩

#print axioms interpGood
#print axioms Good.quant
end Aperture.PRA.Finite.Expr.Plain
