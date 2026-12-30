import OriginalSeedRecoder.Transport.SourceInput
import OriginalSeedRecoder.Transport.SourceSink
import OriginalSeedRecoder.Transport.OmegaSetIndex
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



open Quantifier
open View (enter hNeg hQuant hWk wkNeg wkQuant)
variable {s i j k t e f g a v d n z m x y b r l D : M}

/-! The same two equality slots survive a binder of any sort.  A new
positive binder raises ages even when it is *not* of the equality sort;
its local de Bruijn indices move only in the matching row. -/
theorem enterCol (e s i t : M) :
    col (enter e (S t)) s (underM (S s) i (S t)) = View.older (col (wkScope e) s i) := by
  rw [col,View.enter,View.pushS,sndPair,col,underM]
  by_cases h : s = t
  · subst t;rw [eqvHit _ _ rfl,View.lookupSame]
  rw [eqvMiss _ _ (fun j => h (Equations.inj _ _ j)),View.lookupOther h]

theorem acrossEq (h : Var g f (relation e s j k)) :
    Var (ctxB t g) f (relation (enter e t) s (underM (S s) j t) (underM (S s) k t)) := by
  rcases Checker.peel t with rfl|⟨i,rfl⟩
  · have r := h.next (View.numeral (variableN Z))
    rw [relationWk] at r
    rw [ctxB,condZ,underM,underM,eqvMiss _ _ (Equations.nz _),eqvMiss _ _ (Equations.nz _)]
    simpa only [relation,col,View.enter,View.pushZ,sndPair] using r
  have r := h.poly
  rw [relationWk,relation,View.ageEqual,View.skipInit,View.skipInit] at r
  rw [ctxB,condS,relation,enterCol,enterCol]
  exact r

theorem exBoxAsAll (e s i j t a : M) :
    exBox e s i j t a = side e s i j (bin 7 t (pairN (lit 3) a)) := by
  rw [sideAll,sideNeg,exBox]

theorem exBoxWk (e s i j t a : M) : wk (exBox e s i j t a) = exBox (wkScope e) s i j t a := by
  rw [exBoxAsAll,sideWk,exBoxAsAll]

theorem exBoxH (e s i j t a : M) : height (exBox e s i j t a) = View.qH t (S (depth a)) := by
  rw [exBox,hQuant,hNeg (sideGood (View.normalEnter ..) ..).validity,sideHeight]

#print axioms acrossEq
#print axioms exBoxWk
end Relay
end Aperture.PRA.Finite.Expr.Plain
