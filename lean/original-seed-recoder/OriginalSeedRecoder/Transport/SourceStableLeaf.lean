import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceStableQuant
import OriginalSeedRecoder.Transport.SourceMap

/-! Membership and extensional equality at an arbitrary sort. Stability
    inspects the outer logical form and never recurses on that sort. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
open View
namespace Stable
open PA (plus plusNeat prev previous last newest abstractNeg wkBot normalBot nIntro moreN numN)
variable {M : Type} [Ops M] [Model M]
variable {B : Backend} {v d D s h e g a b x y p q u w t : M}


def eqCert (s x y : M) :=
  let t := P s
  let l := mem t View.fresh (over t x)
  let r := mem t View.fresh (over t y)
  cond s (negCert (neg (eqt (G x) (G y)))) (negBody t (arr (arr l r) (neg (arr r l))))

def memCert (s x y : M) :=
  cond s (negCert (neg (View.atom Z y (G x))))
    (aNegBody (equal s (over s x) View.fresh) (neg (View.atom s (over s y) (variableN Z))))

theorem equalT (n : Clean g) (k : Room (equal s x y) d) :
    Proves nativeB v d D g (eqCert s x y) (stabEq s)
      (arr (double (equal s x y)) (equal s x y)) := by
  rcases casesZS s with rfl | ⟨j,rfl⟩
  · rw [eqZero] at k
    simp only [eqCert,eqZero,stabEq,condZ]
    exact negT n.1 (vNeg (vEqt ..)) k
  · rw [eqSucc] at k
    simp only [eqCert,eqSucc,stabEq,condS,predS]
    exact quantNegT n (vArr (vArr (vMem ..) (vMem ..)) (vNeg (vArr (vMem ..) (vMem ..)))) k

theorem memT (n : Clean g) (k : Room (mem s x y) d) :
    Proves nativeB v d D g (memCert s x y) (stabMem s)
      (arr (double (mem s x y)) (mem s x y)) := by
  rcases casesZS s with rfl | ⟨j,rfl⟩
  · rw [memZero] at k
    simp only [memCert,memZero,stabMem,condZ]
    exact negT n.1 (vNeg (vAtom ..)) k
  · rw [memSucc] at k
    simp only [memCert,memSucc,stabMem,condS]
    exact polyArrowNegT n (vEqual ..) (vNeg (vAtom ..)) k

def atomCert (t s x y : M) :=
  cond t botCert (eqv t O (eqCert s x y) (memCert s x y))

theorem leafT (n : Clean g) (k : Room (leaf t s x y) d) :
    Proves nativeB v d D g (atomCert t s x y) (G (dLeaf t s))
      (arr (double (leaf t s x y)) (leaf t s x y)) := by
  rw [View.leaf] at k
  rw [atomCert,View.leaf,dLeaf]
  by_cases h : t = Z
  · rw [h,condZ] at k
    rw [h,condZ,condZ,eqvHit _ _ rfl,dbot,sndPair]
    exact botT n.1 k
  rw [condNZ h] at k
  rw [condNZ h,condNZ h,eqvMiss _ _ h]
  by_cases m : t = O
  · rw [eqvHit _ _ m] at k
    rw [eqvHit _ _ m,eqvHit _ _ m,eqvHit _ _ m,deq,sndPair]
    exact equalT n k
  rw [eqvMiss _ _ m] at k
  rw [eqvMiss _ _ m,eqvMiss _ _ m,eqvMiss _ _ m,dmem,sndPair]
  exact memT n k

declare_model_quote qeqCert for eqCert [a, b, c] at z
declare_model_quote qmemCert for memCert [a, b, c] at z
declare_model_quote qatomCert for atomCert [a, b, c, d] at z

#print axioms equalT
#print axioms memT
#print axioms leafT
end Stable
end Aperture.PRA.Finite.Expr.Plain
