import OriginalSeedRecoder.Transport.OmegaRename
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

theorem chBot (t : M) : changeAt t bot = bot := by rw [bot,changeRigid,chNumber]

theorem chSn (t x : M) : changeAt t (sn x) = sn (changeAt t x) := by
  rw [sn,chOp (n:=8) (by decide),chNumber,sn]

theorem chSum (t x y : M) : changeAt t (sum x y) = sum (changeAt t x) (changeAt t y) := by
  rw [sum,chOp (n:=6) (by decide),sum]

theorem chTimes (t x y : M) : changeAt t (times x y) = times (changeAt t x) (changeAt t y) := by
  rw [times,chOp (n:=7) (by decide),times]

theorem chEqt (t x y : M) : changeAt t (eqt x y) = eqt (changeAt t x) (changeAt t y) := by
  rw [eqt,changeRigid,chOp (n:=9) (by decide),eqt]

theorem chArr (t a b : M) : changeAt t (arr a b) =
    arr (changeAt t a) (changeAt t b) := by
  simp only [arr,changeArrow,chWk]

theorem chNeg (t a : M) : changeAt t (neg a) =
    neg (changeAt t a) := by
  simp only [neg,chArr,chBot]

theorem chDouble (t a : M) : changeAt t (double a) =
    double (changeAt t a) := by
  simp only [double,chNeg]

theorem chConj (t a b : M) : changeAt t (conj a b) =
    conj (changeAt t a) (changeAt t b) := by
  simp only [conj,chNeg,chArr]

theorem chDisj (t a b : M) : changeAt t (disj a b) =
    disj (changeAt t a) (changeAt t b) := by
  simp only [disj,chNeg,chArr,chDouble]

theorem chEquiv (t a b : M) : changeAt t (equiv a b) =
    equiv (changeAt t a) (changeAt t b) := by
  simp only [equiv,chConj,chArr]

theorem chAtNum (t a b : M) : changeAt t (atNum a b) =
    atNum (changeAt t a) (changeAt t b) := by
  simp only [atNum,changeTagged,chArgs]

theorem chNumeral (t a : M) : changeAt t (numeral a) =
    numeral (changeAt t a) := by
  simp only [numeral,changeUni,chArr,changeArrow,chAtNum,chSn,chFresh,chOne,chNumber,chWk]

theorem chQuant (t s a : M) : changeAt t (quant s a) =
    quant s (changeAt (changeUp t) a) := by
  rcases casesZS s with rfl|⟨s,rfl⟩
  · rw [quantZero,quantZero,changeArrow,chNumeral,chFresh]
  · rw [quantSucc,quantSucc,changeUni]

theorem chUpPlug (i a : M) : changeUp (plugging i a) = plugging (S i) a := by
  simp only [changeUp,plugging,fstPair,sndPair]
theorem chUpRaise (i a : M) : changeUp (raising i a) = raising (S i) a := by
  simp only [changeUp,raising,fstPair,sndPair]
theorem chNormal (x : M) : changeAt (raising Z Z) x = x ↔ machine.normal x := by
  rw [changeShift];rfl
theorem chStrong {x : M} (h : machine.normal x) (i : M) : changeAt (raising i Z) x = x := by
  rw [changeShift,machine.reprint x i Z];exact h
theorem chRaise (x : M) : changeAt (raising Z O) x = wk x := by rw [changeShift];rfl

theorem plugArr (a b i z : M) : machine.plug (arr a b) i z =
    arr (machine.plug a i z) (machine.plug b i z) := by
  rw [← changePlug,chArr,changePlug,changePlug]

theorem nArr {a b : M} (ha : machine.normal a) (hb : machine.normal b) : machine.normal (arr a b) := by
  rw [← chNormal,chArr,chStrong ha,chStrong hb]

theorem wkArr (a b : M) : wk (arr a b) =
    arr (wk a) (wk b) := by
  rw [← chRaise,chArr,chRaise,chRaise]

theorem plugNeg (a i z : M) : machine.plug (neg a) i z =
    neg (machine.plug a i z) := by
  rw [← changePlug,chNeg,changePlug]

theorem nNeg {a : M} (ha : machine.normal a) : machine.normal (neg a) := by
  rw [← chNormal,chNeg,chStrong ha]

theorem wkNeg (a : M) : wk (neg a) =
    neg (wk a) := by
  rw [← chRaise,chNeg,chRaise]

theorem plugDouble (a i z : M) : machine.plug (double a) i z =
    double (machine.plug a i z) := by
  rw [← changePlug,chDouble,changePlug]

theorem nDouble {a : M} (ha : machine.normal a) : machine.normal (double a) := by
  rw [← chNormal,chDouble,chStrong ha]

theorem wkDouble (a : M) : wk (double a) =
    double (wk a) := by
  rw [← chRaise,chDouble,chRaise]

theorem plugConj (a b i z : M) : machine.plug (conj a b) i z =
    conj (machine.plug a i z) (machine.plug b i z) := by
  rw [← changePlug,chConj,changePlug,changePlug]

theorem nConj {a b : M} (ha : machine.normal a) (hb : machine.normal b) : machine.normal (conj a b) := by
  rw [← chNormal,chConj,chStrong ha,chStrong hb]

theorem wkConj (a b : M) : wk (conj a b) =
    conj (wk a) (wk b) := by
  rw [← chRaise,chConj,chRaise,chRaise]

theorem plugDisj (a b i z : M) : machine.plug (disj a b) i z =
    disj (machine.plug a i z) (machine.plug b i z) := by
  rw [← changePlug,chDisj,changePlug,changePlug]

theorem nDisj {a b : M} (ha : machine.normal a) (hb : machine.normal b) : machine.normal (disj a b) := by
  rw [← chNormal,chDisj,chStrong ha,chStrong hb]

theorem wkDisj (a b : M) : wk (disj a b) =
    disj (wk a) (wk b) := by
  rw [← chRaise,chDisj,chRaise,chRaise]

theorem plugEquiv (a b i z : M) : machine.plug (equiv a b) i z =
    equiv (machine.plug a i z) (machine.plug b i z) := by
  rw [← changePlug,chEquiv,changePlug,changePlug]

theorem nEquiv {a b : M} (ha : machine.normal a) (hb : machine.normal b) : machine.normal (equiv a b) := by
  rw [← chNormal,chEquiv,chStrong ha,chStrong hb]

theorem wkEquiv (a b : M) : wk (equiv a b) =
    equiv (wk a) (wk b) := by
  rw [← chRaise,chEquiv,chRaise,chRaise]

theorem plugAtNum (a b i z : M) : machine.plug (atNum a b) i z =
    atNum (machine.plug a i z) (machine.plug b i z) := by
  rw [← changePlug,chAtNum,changePlug,changePlug]

theorem nAtNum {a b : M} (ha : machine.normal a) (hb : machine.normal b) : machine.normal (atNum a b) := by
  rw [← chNormal,chAtNum,chStrong ha,chStrong hb]

theorem wkAtNum (a b : M) : wk (atNum a b) =
    atNum (wk a) (wk b) := by
  rw [← chRaise,chAtNum,chRaise,chRaise]

theorem plugNumeral (a i z : M) : machine.plug (numeral a) i z =
    numeral (machine.plug a i z) := by
  rw [← changePlug,chNumeral,changePlug]

theorem nNumeral {a : M} (ha : machine.normal a) : machine.normal (numeral a) := by
  rw [← chNormal,chNumeral,chStrong ha]

theorem wkNumeral (a : M) : wk (numeral a) =
    numeral (wk a) := by
  rw [← chRaise,chNumeral,chRaise]

theorem plugQuant (s a i z : M) : machine.plug (quant s a) i z =
    quant s (machine.plug a (S i) z) := by
  rw [← changePlug,chQuant,chUpPlug,changePlug]

theorem nQuant {s a : M} (ha : machine.normal a) : machine.normal (quant s a) := by
  rw [← chNormal,chQuant,chUpRaise,chStrong ha]

theorem wkQuant (s a : M) : wk (quant s a) =
    quant s (machine.shift a O O) := by
  rw [← chRaise,chQuant,chUpRaise,changeShift]; rfl


#print axioms chNumeral
#print axioms nQuant
#print axioms wkEquiv
end Aperture.PRA.Finite.View
