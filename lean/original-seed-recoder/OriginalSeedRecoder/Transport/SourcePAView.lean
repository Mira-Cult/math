import OriginalSeedRecoder.Transport.SourcePAEquation
import OriginalSeedRecoder.Transport.ReviewAxioms

/-! The six stock PA axioms interpreted in their actual local scope. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
open View
namespace PA
variable {M : Type} [Ops M] [Model M]
variable {B : Backend} {v d D g a b x y p q u w t : M}


open Aperture.Graded.PrimitiveDescent
open Z3Source (NumTm Fm)
def rN (e : M) (a : NumTm) := View.num e (lit (Walk.num a))
def rF (e : M) (a : Fm) := View.interp e (lit (Walk.form a))

theorem hereN (e : M) : F (enter e Z) = consN firstX (F (wkScope e)) := by
  rw [View.enter,View.push,condZ,fstPair];rfl
theorem n0 (e : M) : rN (enter e Z) (.var 0) = firstX := by
  rw [rN,Walk.num,litPair]
  change View.num _ (pairN Z Z) = _
  rw [View.numVar,hereN,nthHere]
theorem n1 (e : M) : rN (enter (enter e Z) Z) (.var 1) = secondX := by
  rw [rN,Walk.num,litPair]
  change View.num _ (pairN Z (S Z)) = _
  rw [View.numVar,hereN,nthThere,wkScope,chScope,fstPair,←chNth,hereN,nthHere,
    chRaise,firstX,wkv]
  rfl
theorem nZero (e : M) : rN e .zero = niZero := by
  rw [rN,Walk.num,litPair]
  exact numZero ..
theorem nSucc (e : M) (a : NumTm) : rN e (.succ a) = sn (rN e a) := by
  rw [rN,Walk.num,litPair,numSucc];rfl
theorem nAdd (e : M) (a b : NumTm) : rN e (.add a b) = sum (rN e a) (rN e b) := by
  rw [rN,Walk.num,litPair,litPair,numPair (Exec.ltLit (show 2 < 3 by decide)),
    fstPair,sndPair,mix,eqvHit _ _ rfl];rfl
theorem nMul (e : M) (a b : NumTm) : rN e (.mul a b) = times (rN e a) (rN e b) := by
  rw [rN,Walk.num,litPair,litPair,numPair (Exec.ltLit (show 2 < 4 by decide)),
    fstPair,sndPair,mix,eqvMiss _ _ (ltNe (Exec.ltLit (show 3 < 4 by decide))).symm];rfl
theorem fEq (e : M) (a b : NumTm) :
    rF e (.eqN a b) = double (eqt (rN e a) (rN e b)) := by
  rw [rF,Fm.eqN,Walk.form,Walk.term,Walk.term]
  simp only [litPair]
  change interp e (pairN O (pairN Z (pairN (pairN Z _) (pairN Z _)))) = _
  rw [interpEq,eqZero,tmNum,tmNum,point,point,sndPair,sndPair];rfl
theorem fAll (e : M) (a : Fm) : rF e (.all .nat a) = quant Z (rF (enter e Z) a) := by
  rw [rF,Walk.form,litPair,litPair,interpQuant (leR _),quantify,eqvHit _ _ rfl,
    fstPair,sndPair];rfl
theorem fNot (e : M) (a : Fm) : rF e (.neg a) = neg (rF e a) := by
  rw [rF,Walk.form,litPair,interpNeg];rfl
theorem fImp (e : M) (a b : Fm) : rF e (.imp a b) = arr (rF e a) (rF e b) := by
  rw [rF,Walk.form,litPair,litPair,interpPair (Exec.ltLit (show 3 < 4 by decide))
    (Exec.ltLit (show 4 < 7 by decide)),fstPair,sndPair,connective,eqvHit _ _ rfl];rfl

#print axioms fEq
#print axioms n1
end PA
end Aperture.PRA.Finite.Expr.Plain
