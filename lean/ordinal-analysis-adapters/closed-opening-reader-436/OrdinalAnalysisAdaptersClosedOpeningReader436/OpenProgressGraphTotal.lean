import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressRelabel
import ParameterFreeReadersCoding.PRGraphEquations
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open PRSource Aperture.Bridge
noncomputable section
variable {R : Nat→Nat→Prop}
variable {base : Nat→List Nat→Bool} {B : Bank}

/-- The external progression symbol is 1, and actual PR graph names
are positive even numbers. Reserve it without changing any literal
graph formula. -/
def eraseExternal (s : Nat) : Nat := if s=1 then 0 else s
def stableTruth (base : Nat→List Nat→Bool) (s : Nat) (args : List Nat) : Bool :=
  base (eraseExternal s) args

theorem eraseExternalGraph {n : Nat} (p : PR n) :
    eraseExternal (graphSymbol p)=graphSymbol p := by
  unfold eraseExternal
  have h : graphSymbol p≠1 := by unfold graphSymbol;omega
  simp [h]

theorem thresholdRelabel (y s : Nat) (args : List Nat) :
    thresholdTruth R base 1 y (eraseExternal s) args=stableTruth base s args := by
  unfold thresholdTruth stableTruth
  have h : eraseExternal s≠1 := by
    unfold eraseExternal
    split <;> omega
  simp [h]

theorem stableGraphParity (parity : GraphParity base) : GraphParity (stableTruth base) := by
  intro n p y xs hxs
  unfold stableTruth
  rw [eraseExternalGraph]
  exact parity p y xs hxs

@[simp] theorem relabelGraphAtom {n : Nat} (p : PR n) (xs : List NTerm) (y : NTerm) :
    (graphAtom p xs y).mapSymbols eraseExternal=graphAtom p xs y := by
  simp [graphAtom,Formula.mapSymbols,eraseExternalGraph]
@[simp] theorem relabelGraphTotal {n : Nat} (p : PR n) (xs : List NTerm) :
    (total p xs).mapSymbols eraseExternal=total p xs := by
  simp [total,graphBody,Formula.mapSymbols]

/-- Actual finite source proof of every PR graph's totality, with the
same proof term valid at every external-P threshold valuation. -/
def uniformGraphTotal (parity : GraphParity base) {n : Nat} (p : PR n)
    (xs : List NTerm) (hxs : xs.length=n) :
    ParametricProof B (thresholdTruth R base 1) [total p xs] := by
  have d := prGraphTotal (B:=emptyBank) (stableGraphParity parity) p xs hxs
  have q := d.relabelParametric (B:=B) (truth:=thresholdTruth R base 1)
    eraseExternal (thresholdRelabel (R:=R) (base:=base))
  simpa only [List.map_cons,List.map_nil,relabelGraphTotal] using q

def eqGraphSymbol : Nat := graphSymbol (.proj (0:Fin 1))
theorem eqGraphParity (parity : GraphParity base) (w x y : Nat) :
    thresholdTruth R base 1 w eqGraphSymbol [x,y]=true ↔ x=y := by
  change base eqGraphSymbol [x,y]=true ↔ x=y
  unfold eqGraphSymbol
  have e := parity (.proj (0:Fin 1)) x [y] rfl
  exact e

#print axioms uniformGraphTotal
#print axioms eqGraphParity
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
