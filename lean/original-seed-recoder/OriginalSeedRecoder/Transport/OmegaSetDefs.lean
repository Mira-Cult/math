import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.OmegaSpan
import OriginalSeedRecoder.Transport.OmegaLiftSet
import OriginalSeedRecoder.Transport.ReviewSchemas
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

open Aperture.PRA.Finite.Printer (arrN blankN hitN boxN cardHeight maximumN maxLeft maxRight)
open Aperture.PRA.Finite.Expr.Plain (nativeB Wired hitWN)
local notation "printW" => Aperture.PRA.Finite.Printer.cardN
variable {v d w u z a b x y c i s t r f : M}
open Aperture.PRA.Finite.Expr.Plain (noWire dblWN andWN orWN bothWN quantWN memberWN equalWN)

/-! Source-level receiver types and finite witnesses. None is a
function from arbitrary future objects to a typing judgment. -/

def pt (x : M) := point Z x
def witness (s a e : M) := name (interp (enter e s) a)
def alias (s i b : M) :=
  name (tagged s (cond s i (S i)) (args (wk b) (variableN Z)))
def forward (s e j : M) :=
  let p := lookup s j (G e)
  alias s (F p) (G p)
def inside (s e a x : M) :=
  arr (equal (S s) (over (S s) (pt x)) fresh)
    (double (ageShift O (interp (enter e (S s)) a)))
def scopeBox (s e a x : M) := uni (inside s e a x)
def component (e a s : M) := cond s (double (interp (enter e Z) a))
    (scopeBox (P s) (wkScope e) a (variableN Z))
def specialized (e a s : M) := quant s (equiv (component e a s) (interp (enter e s) a))
def specFormula (s a : M) :=
  Checker.bin 7 s (Checker.bic (Checker.membership s Z) (Checker.liftM (S s) Z a))

declare_model_quote qpt for pt [a] at v

declare_model_quote qwitness for witness [a, b, c] at v

declare_model_quote qalias for alias [a, b, c] at v

declare_model_quote qforward for forward [a, b, c] at v

declare_model_quote qinside for inside [a, b, c, d] at v

declare_model_quote qscopeBox for scopeBox [a, b, c, d] at v

declare_model_quote qcomponent for component [a, b, c] at v

declare_model_quote qspecialized for specialized [a, b, c] at v

declare_model_quote qspecFormula for specFormula [a, b] at v unfolding [specFormula, Checker.bin, Checker.bic, Checker.membership]


theorem componentZero (e a : M) : component e a Z = double (interp (enter e Z) a) := condZ ..
theorem componentSet (e a t : M) :
    component e a (S t) = scopeBox t (wkScope e) a (variableN Z) := by
  rw [component,condS,predS]
theorem chName (u x : M) : changeAt u (name x) = name (changeAt (changeUp u) x) := by
  rw [changeAt,changeAt,changeUp,fstPair,sndPair,fstPair,sndPair]
  rcases casesZS (F u) with p|⟨v,p⟩
  · rw [p,condZ,condZ,plugName]
  · rw [p,condS,condS,shiftName]
theorem nameNormal {a : M} (u : machine.normal a) : machine.normal (name a) := by
  rw [← chNormal,chName,chUpRaise,chStrong u]
theorem witnessNormal (s a e : M) : machine.normal (witness s a e) :=
  nameNormal (nInterp (normalEnter ..) _)
theorem chWitness (u s a e : M) : changeAt u (witness s a e) = witness s a (chScope u e) := by
  rw [witness,chName,chInterp,chEnter];rfl
theorem wkWitness (s a e : M) : wk (witness s a e) = witness s a (wkScope e) := by
  rw [← chRaise,chWitness];rfl
theorem chAlias (u s i b : M) : changeAt u (alias s i b) = alias s i (changeAt u b) := by
  rw [alias,chName,changeTagged,chArgs,chFresh,chWk];rfl
theorem wkAlias (s i b : M) : wk (alias s i b) = alias s i (wk b) := by
  rw [← chRaise,chAlias,chRaise]
theorem aliasNormal (s i : M) (u : machine.normal b) : machine.normal (alias s i b) := by
  rw [← chNormal,chAlias,chStrong u]

#print axioms witnessNormal
#print axioms wkAlias
end Aperture.PRA.Finite.View
