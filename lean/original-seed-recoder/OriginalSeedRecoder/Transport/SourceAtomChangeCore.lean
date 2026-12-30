import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceStablePoly
import OriginalSeedRecoder.Transport.SourceAtomPoint
import OriginalSeedRecoder.Transport.OmegaAgeMem

/-! Arithmetized set transport: changing the **point** of membership.
The outer share binds the member; replay through a fresh name specializes
that saved proof, and transitivity reroutes the incoming equality. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
open View
open PA (plus plusNeat prev previous last newest abstractNeg wkBot normalBot nIntro moreN numN)
variable {M : Type} [Ops M] [Model M]
variable {B : Backend} {v d D s h e g a b x y p q u w t c xs ys n : M}


variable {z f : M}
namespace PointChange
open Stable (under wkUni underAge hUnder vUnder prevAs)

def rise (x : M) := onPt (raising Z O) x
def lhs (s x : M) := equal (S s) (over (S s) x) View.fresh
def rhs (s z : M) := View.double (View.atom (S s) (over (S s) z) (variableN Z))
def mat (s x z : M) := arr (lhs s x) (rhs s z)
def cp (a : M) := repeatAt (wk a) (variableN O) (prev (uni (ageShift O (under (under a)))))

theorem unpack (s x z : M) : mem (S s) x z = uni (mat s x z) := memSucc ..
theorem normalRise (x : M) : machine.normal (G (rise x)) := by
  rw [rise,onTerm,chRaise];exact machine.normalShift ..
theorem normalOver (s x : M) : machine.normal (G (over s x)) := by
  rw [over,point,sndPair];exact machine.normalShift ..
theorem nf : machine.normal (G (View.fresh : M)) := by
  rw [View.fresh,point,sndPair];exact PA.normalVar _
theorem GoodL (s x : M) : Good (lhs s x) := ⟨nEqual _ (normalOver ..) nf,mEqual ..⟩
theorem nR (s z : M) : machine.normal (rhs s z) := by
  apply nDouble
  rw [←chNormal,chAtom,onNormal (normalOver ..),chStrong (PA.normalVar _)]
theorem vR (s z : M) : valid (rhs s z) := vDouble (vAtom ..)
theorem vM (s x z : M) : valid (mat s x z) := vArr (vEqual ..) (vR ..)
theorem nM (s x z : M) : machine.normal (mat s x z) := nArr (GoodL ..).1 (nR ..)

theorem polyRise (s x : M) : skip Z (S s) (rise x) = over (S s) x := by
  rw [skipS,rise,onAge,onTerm,chRaise,over,moreSucc,later,Exec.large (leZ _)]

theorem polyLink (b : Var g f (equal (S s) x y)) :
    Var (lift (weak g)) f (equal (S s) (over (S s) x) (over (S s) y)) := by
  have z := b.poly
  rw [wkEqual,ageEqual,← rise.eq_def,← rise.eq_def,
    polyRise,polyRise] at z
  exact z

theorem cpT (ok : machine.normal a) (va : valid a) (m : height a ≤ₚ d) (u g : M) :
    Proves nativeB v d D (plus (lift (weak (consN (uni a) g))) u)
      (cp a) (replayN (varN O)) (wk a) := by
  have n : wk (ageShift Z (wk (uni a))) = uni (ageShift O (under (under a))) := by
    rw [wkUni,ageUni,wkUni]
    exact congrArg uni (underAge (vUnder va))
  have b := prevAs (B:=nativeB) (v:=v) (d:=d) (D:=D) (lift (weak g)) (wk u) n
  have h : height (under (under a)) ≤ₚ d := by rw [hUnder (vUnder va),hUnder va];exact m
  have f := b.replayOne (PA.normalVar O) h (vUnder (vUnder va))
  have k := congrArg wk (newestOpen ok)
  change wk (opened (under a) (variableN Z)) = wk a at k
  rw [Stable.wkOpened,PA.wkv] at k
  change opened (under (under a)) (variableN O) = wk a at k
  rw [k] at f
  rw [PA.plus,weakCons,liftCons]
  exact f

theorem cap (m : eH (S s) ⊕ₚ lit 12 ≤ₚ d) : S (mH (S s)) ≤ₚ d := by
  have t := leTrans (leAddLeft (eH (S s)) (Exec.ltLit (show 2 < 12 by decide))) m
  rw [mHSucc]
  simp only [lit,addS,addZ] at t;exact t
theorem hM (m : eH (S s) ⊕ₚ lit 12 ≤ₚ d) (x z : M) : height (uni (mat s x z)) ≤ₚ d := by
  rw [←unpack,hMem];exact leTrans (leStep _) (cap m)
theorem hT (m : eH (S s) ⊕ₚ lit 12 ≤ₚ d) (x z : M) : height (mat s x z) ≤ₚ d := by
  have h := hM m x z
  rw [heightUni] at h
  exact leTrans (leStep _) h

def outer (g s x z : M) := consN (mem (S s) x z) g
def inner (g s x y z : M) := plus (lift (weak (outer g s x z))) (lhs s y)

theorem cpApply (m : eH (S s) ⊕ₚ lit 12 ≤ₚ d) (x y z g : M) :
    Proves nativeB v d D (inner g s x y z) (cp (mat s x z)) (replayN (varN O))
      (arr (wk (lhs s x)) (wk (rhs s z))) := by
  rw [inner,outer,unpack,←wkArr]
  exact cpT (nM ..) (vM ..) (hT m ..) _ _

theorem keepLeft (b : Var (outer g s x z) f (equal (S s) x y)) :
    Proves nativeB v d D (inner g s x y z) (fetchAt (inner g s x y z) f)
      (useN (width (inner g s x y z)) f)
      (equal (S s) (rise (over (S s) x)) (rise (over (S s) y))) := by
  have t := (polyLink b).next (wk (lhs s y))
  rw [wkEqual] at t
  exact t.get
theorem keepRight (g s x y z : M) :
    Proves nativeB v d (consN O D)
      (plus (inner g s x y z) (equal (S s) (rise (over (S s) x)) (rise (over (S s) y))))
      (prev (wk (wk (lhs s y)))) (varN O)
      (wk (equal (S s) (rise (over (S s) y)) (rise View.fresh))) := by
  have T : equal (S s) (rise (over (S s) y)) (rise View.fresh) = wk (lhs s y) :=
    (wkEqual ..).symm
  rw [T]
  exact previous ..

declare_model_quote qrise for rise [a] at z unfolding [rise, raising]
declare_model_quote qlhs for lhs [a, b] at z
declare_model_quote qrhs for rhs [a, b] at z
declare_model_quote qmat for mat [a, b, c] at z
declare_model_quote qcp for cp [a] at z
declare_model_quote qouter for outer [a, b, c, d] at z
declare_model_quote qinner for inner [a, b, c, d, e] at z

end PointChange
end Aperture.PRA.Finite.Expr.Plain
