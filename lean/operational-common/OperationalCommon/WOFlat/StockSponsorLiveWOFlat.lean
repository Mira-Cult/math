import OperationalCommon.WOLocate.StockSponsorLiveWOLocate


/-!
**Search terms** · one-point valuation for every sort, compulsory Stock
cut, analytic fragment obstruction. Recursive predicate forbids two
constructor patterns, set existential and universal over a negation.
The only failing theory leaves need one of these two patterns.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

namespace Pivot

open StockTheoryLeafEnvelope (Root seek move)
open StockIndexedSourceScopedRoute (child scopedChild lookupScope)
open Aperture.Model (side add)


def pos : Fm → Bool
  | .neg _ => false
  | _ => true

def small : Fm → Bool
  | .all _ a => pos a && small a
  | .ex s a => decide (s = .nat) && small a
  | .neg a => small a
  | .and a b | .or a b | .imp a b => small a && small b
  | _ => true

def one : Fm → Bool
  | .bot => false
  | .mem _ _ _ | .eq _ _ _ => true
  | .neg a => !one a
  | .imp a b => !one a || one b
  | .and a b => one a && one b
  | .or a b => one a || one b
  | .ex _ a | .all _ a => one a

def fits (v : Bool) (a : Fm) := small a = true ∧ one a = v

def Valid (q : Z3Source.Seq) := side (fits true) q.ant → side (fits false) q.suc → False

variable {a : Fm} {s : SortTy} {n : Nat} {x : Tm}

theorem posLift : pos (a.lift s n) = pos a := by cases a <;> rfl

theorem posSubst : pos (a.subst s n x) = pos a := by cases a <;> rfl

theorem sub : one (a.subst s n x) = one a ∧ small (a.subst s n x) = small a := by
  induction a generalizing n x <;>
    simp_all only [Fm.subst,one,small,posSubst,forall_and,and_self]

theorem lift : one (a.lift s n) = one a ∧ small (a.lift s n) = small a := by
  induction a generalizing n <;>
    simp_all only [Fm.lift,one,small,posLift,forall_and,and_self]

theorem inst {v : Bool} : fits v (a.subst s n x) ↔ fits v a := by
  rw [fits,sub.1,sub.2]
  rfl

theorem raised (l : List Fm) (v : Bool) (r : SortTy) :
    side (fits v) (l.map (Fm.lift r 0)) ↔ side (fits v) l := by
  simp [Model.side,fits,lift.1,lift.2]

theorem lowCut {a : Fm} (e : small a) : fits true a ∨ fits false a := by
  cases v : one a
  · exact .inr ⟨e,v⟩
  · exact .inl ⟨e,v⟩

theorem pa (ax : PAAxiom) : ¬ fits false ax.formula := by unfold fits; cases ax <;> decide

theorem ind (a : Fm) : ¬ fits false (indFormula a) := by
  unfold fits indFormula
  simp only [one,sub.1]
  cases one a <;> simp

theorem ext (e : SortTy) : ¬ fits false (extFormula e) := by
  simp only [fits,extFormula,one,Fm.iff,Bool.true_and,Bool.not_true,Bool.false_or,
    Bool.true_eq_false,and_false,not_false_eq_true]

end Pivot

end StockSponsor.Live.WOEditor
