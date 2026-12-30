import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceCut
import OriginalSeedRecoder.Transport.PortCongr
import OriginalSeedRecoder.Transport.PortDelay
import OriginalSeedRecoder.Transport.OmegaSlots
import OriginalSeedRecoder.Transport.OmegaDepthChange

/-! A positive substitution moves an input to the one place where the
    receiving formula consumes it. We first describe both visible types
    before programming that relocation on numbers. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

namespace Relay
open View (arr neg double conj disj quant equal interp tm lookup wkScope Normal depth)
open Checker (bin substM underM)
open Exec (ltLit less large small)


def col (e s j : M) := lookup s j (G e)
def relation (e s j k : M) := equal (S s) (col e s j) (col e s k)
def side (e s i j a : M) := interp e (substM (S s) i (pairN (S s) j) a)
def exBox (e s i j t a : M) :=
  quant t (neg (side (View.enter e t) s (underM (S s) i t) (underM (S s) j t) a))
declare_model_quote qSourcecol for col [e, s, j]
declare_model_quote qSourcerelation for relation [e, s, j, k]
declare_model_quote qSourceside for side [e, s, i, j, a] unfolding [side, Checker.substM]
declare_model_quote qSourceexBox for exBox [e, s, i, j, t, a] unfolding [exBox, Checker.underM]

variable {s i j k e a g D : M}
theorem sideGood (h : Normal e) (s i j a : M) : Good (side e s i j a) :=
  interpGood h _
theorem relationGood (h : Normal e) (s j k : M) : Good (relation e s j k) :=
  ⟨View.nEqual _ (View.nLookup h ..) (View.nLookup h ..),mEqual ..⟩
theorem relationHeight (e s j k : M) : height (relation e s j k) = View.eH (S s) :=
  View.hEqual ..
theorem sideHeight (e s i j a : M) : height (side e s i j a) = depth a := by
  rw [side,View.hInterp,View.depthSub]
theorem sideWk (e s i j a : M) : wk (side e s i j a) = side (wkScope e) s i j a :=
  View.wkInterp ..
theorem relationWk (e s j k : M) : wk (relation e s j k) = relation (wkScope e) s j k := by
  rw [relation,relation,View.wkEqual,col,col,col,col,wkScope,View.chScope,sndPair,←View.chLookup,←View.chLookup]
theorem sideNeg (e s i j a : M) :
    side e s i j (pairN (lit 3) a) = neg (side e s i j a) := by
  rw [side,Checker.subNegM,View.interpNeg];rfl
theorem sidePair {t : M} (lo : lit 3 <ₚ t) (hi : t <ₚ lit 7) (e s i j a b : M) :
    side e s i j (pairN t (pairN a b)) =
    View.connective t (side e s i j a) (side e s i j b) := by
  rw [side,Checker.subPairM lo hi,View.interpPair lo hi,fstPair,sndPair];rfl
theorem sideImp (e s i j a b : M) :
    side e s i j (bin 4 a b) = arr (side e s i j a) (side e s i j b) := by
  rw [bin,sidePair (ltLit (show 3 < 4 by decide)) (ltLit (show 4 < 7 by decide)),
    View.connective,eqvHit _ _ rfl]
theorem sideAnd (e s i j a b : M) :
    side e s i j (bin 5 a b) = conj (side e s i j a) (side e s i j b) := by
  rw [bin,sidePair (ltLit (show 3 < 5 by decide)) (ltLit (show 5 < 7 by decide)),View.connective]
  simp (config:={decide:=true}) only [eqvLit,ite_false,ite_true]
theorem sideOr (e s i j a b : M) :
    side e s i j (bin 6 a b) = disj (side e s i j a) (side e s i j b) := by
  rw [bin,sidePair (ltLit (show 3 < 6 by decide)) (ltLit (show 6 < 7 by decide)),View.connective]
  simp (config:={decide:=true}) only [eqvLit,ite_false]
theorem sideAll (e s i j t a : M) :
    side e s i j (bin 7 t a) =
      quant t (side (View.enter e t) s (underM (S s) i t) (underM (S s) j t) a) := by
  rw [bin,side,Checker.subQuantM (leR _),View.liftSlot,View.interpQuant (leR _),
    fstPair,sndPair,View.quantify,eqvHit _ _ rfl];rfl
theorem sideEx {b : M} (hb : lit 8 ≤ₚ b) (e s i j t a : M) :
    side e s i j (pairN b (pairN t a)) = neg (exBox e s i j t a) := by
  have q := leTrans (leStep (lit 7)) hb
  rw [side,Checker.subQuantM q,View.liftSlot,View.interpQuant q,fstPair,sndPair,View.quantify,
    eqvMiss _ _ (ltNe (show lit 7 <ₚ b from hb)).symm];rfl
theorem boxGood (e s i j t a : M) : Good (exBox e s i j t a) :=
  ((sideGood (View.normalEnter e t) s _ _ a).neg).quant t

#print axioms sideAll
#print axioms relationWk
end Relay
end Aperture.PRA.Finite.Expr.Plain
