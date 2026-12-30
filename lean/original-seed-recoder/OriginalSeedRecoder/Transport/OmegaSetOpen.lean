import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.OmegaSetDefs
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

open Aperture.PRA.Finite.Printer (arrN blankN hitN boxN cardHeight maximumN maxLeft maxRight)
open Aperture.PRA.Finite.Expr.Plain (nativeB Wired hitWN)
local notation "printW" => Aperture.PRA.Finite.Printer.cardN
variable {v d w u z a b x y c i s t r f : M}
open Aperture.PRA.Finite.Expr.Plain (noWire dblWN andWN orWN bothWN quantWN memberWN equalWN)

def part (s e a x : M) := interp (push e (S s) x) a
def edge (s x y : M) := equal (S s) (older (pt x)) (pt y)
declare_model_quote qpart for part [a, b, c, d] at v


declare_model_quote qedge for edge [a, b, c] at v



theorem partW (s e a x : M) : wk (part s e a x) = part s (wkScope e) a (wk x) := by
  rw [part,← chRaise,chInterp,chPush,chRaise];rfl

theorem partShiftW (s e a x z : M) :
    wk (ageShift z (part s e a x)) = ageShift z (part s (wkScope e) a (wk x)) := by
  have m : mobile z (part s e a x) := by
    rcases casesZS z with rfl|⟨j,rfl⟩
    · exact Plain.interpMobile ..
    · exact (mobileSucc ..).2 (vInterp ..)
  rw [← chRaise,(changeLaws m _).2.2,chRaise,partW]

theorem onOld (u p : M) : onPt u (older p) = older (onPt u p) := by
  simp only [older,onTerm,onAge,point,onPair]
theorem onPoint (u x : M) : onPt u (pt x) = pt (changeAt u x) := onPair ..

theorem edgeW (s x y : M) : wk (edge s x y) = edge s (wk x) (wk y) := by
  rw [edge,← chRaise,chEqual,onOld,onPoint,onPoint,chRaise,chRaise];rfl

theorem chInside (u s e a x : M) :
    changeAt (changeUp u) (inside s e a x) = inside s (chScope u e) a (changeAt u x) := by
  rw [inside,chArr,chEqual,onOver,onFresh,onPoint,chDouble,(changeLaws (vInterp ..) _).2.2,
      chInterp,chEnter];rfl

theorem chBox (u s e a x : M) :
    changeAt u (scopeBox s e a x) = scopeBox s (chScope u e) a (changeAt u x) := by
  rw [scopeBox,changeUni,chInside];rfl

theorem wkBox (s e a x : M) : wk (scopeBox s e a x) = scopeBox s (wkScope e) a (wk x) := by
  rw [← chRaise,chBox,chRaise];rfl

theorem chComponent (u e a s : M) :
    changeAt (changeUp u) (component e a s) = component (chScope u e) a s := by
  rcases casesZS s with rfl|⟨t,rfl⟩
  · rw [componentZero,chDouble,chInterp,chEnter,componentZero]
  · rw [componentSet,chBox,chWeak,chFresh,componentSet]

theorem wkComponent (e a s : M) :
    machine.shift (component e a s) O O = component (wkScope e) a s := by
  have h := chComponent (raising Z O) e a s
  rw [chUpRaise,changeShift] at h
  exact h

theorem wkSpecialized (e a s : M) :
    wk (specialized e a s) = specialized (wkScope e) a s := by
  rw [← chRaise,specialized,chQuant,chEquiv,chComponent,chInterp,chEnter];rfl

theorem openOver (s y : M) (u : machine.normal x) :
    onPt (plugging Z y) (over (S s) (pt x)) = older (pt x) := by
  have h : machine.plug (wk x) Z y = x := openedWk _ _ u
  simp only [over,more,pt,point,onPair,sndPair,changePlug,h,condS,older]

theorem openPoint (v : machine.normal y) :
    onPt (plugging Z y) fresh = pt y := by
  have h : machine.plug (variableN Z) Z y = y := openedFresh v
  simp only [fresh,pt,point,onPair,changePlug,h]

theorem openInside {e : M} (s : M) (h : Normal e) (u : machine.normal x) (v : machine.normal y) (a : M) :
    opened (inside s e a x) y = arr (edge s x y) (double (ageShift O (part s e a y))) := by
  have he := openInterp h v (S s) a
  rw [opened] at he
  rw [inside,opened,plugArr,plugEqual,openOver s _ u,openPoint v,plugDouble,
      agePlug (vInterp ..),he];rfl

#print axioms openInside
#print axioms wkSpecialized
end Aperture.PRA.Finite.View
