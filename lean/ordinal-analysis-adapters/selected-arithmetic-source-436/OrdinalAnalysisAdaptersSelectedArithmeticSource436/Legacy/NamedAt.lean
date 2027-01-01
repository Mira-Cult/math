import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.NamedRep
import L2Logic.PRRecWitnesses
import L2Logic.AlphaRename

/-! A reserved-name variant of the original least-closed-set graph.
The caller chooses fresh starting number and set names only once;
recursive binders occupy the subsequent blocks. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace L2Logic.ACA0.Context
open L2Logic.L2
open PALogic.Spec.PA (Term)
open PALogic.PAControls
open Aperture.Bridge

def legacyRepAt : {n : Nat} → Nat → Nat → PR n → (Fin n→Term)→Term→L2.Form
  | _,_,_,.zero,_,y=>.eq y .zero
  | _,_,_,.succ,xs,y=>.eq y (.succ (xs 0))
  | _,_,_,.proj i,xs,y=>.eq y (xs i)
  | _,lo,X,.comp (m:=m) f gs,xs,y=>
    let vs : Fin m→Term:=fun i=>.var (lo+i.val)
    legacyExVec lo m (.and (legacyConjunction m (fun i=>legacyRepAt (lo+m) X (gs i) xs (vs i)))
      (legacyRepAt (lo+m) X f vs y))
  | _,lo,X,.recN b s,xs,y=>
    let rest:=fun i=>xs i.succ
    let i:=Term.var lo
    let r:=Term.var (lo+1)
    let z:=Term.var (lo+2)
    let base:=L2.Form.all0 lo (.imp (legacyRepAt (lo+1) (X+1) b rest i)
      (.mem (squarePair .zero i) X))
    let step:=L2.Form.all0 lo (.all0 (lo+1) (.all0 (lo+2) (.imp
      (.and (.mem (squarePair i r) X) (legacyRepAt (lo+3) (X+1) s (Fin.cases r (Fin.cases i rest)) z))
      (.mem (squarePair (.succ i) z) X))))
    .all1 X (.imp (.and base step) (.mem (squarePair (xs 0) y) X))

theorem legacyExVecFreeSet (lo m : Nat) (p : L2.Form) :
    (legacyExVec lo m p).freeSetVars=p.freeSetVars := by
  induction m generalizing p lo with
  | zero=>rfl
  | succ m ih=>simp [legacyExVec,ih,Form.ex0,Form.freeSetVars]

theorem legacyConjFreeSet {m : Nat} (f : Fin m→L2.Form) (h : ∀ i, (f i).freeSetVars=[]) :
    (legacyConjunction m f).freeSetVars=[] := by
  induction m with
  | zero=>rfl
  | succ m ih=>simp [legacyConjunction,Form.and,Form.freeSetVars,h,ih]

theorem legacyRepAtFreeSet {n : Nat} (p : PR n) (lo X : Nat) (xs : Fin n→Term) (y : Term) :
    (legacyRepAt lo X p xs y).freeSetVars=[] := by
  induction p generalizing lo X y with
  | zero | succ | proj=>rfl
  | @comp n m f gs ih jh=>
    simp only [legacyRepAt,legacyExVecFreeSet,Form.and,Form.freeSetVars,ih]
    simpa only [List.append_nil] using legacyConjFreeSet _ (fun i=>jh i _ _ _ _)
  | recN b s ih jh=>
    simp [legacyRepAt,Form.and,Form.freeSetVars,ih,jh]

theorem legacyExVecSubst (lo m x : Nat) (t : Term) (p : L2.Form) (h : x<lo) :
    (legacyExVec lo m p).subst0 x t=legacyExVec lo m (p.subst0 x t) := by
  induction m generalizing lo p with
  | zero=>rfl
  | succ m ih=>
    rw [legacyExVec,ih _ _ (by omega),legacyExVec]
    simp [Form.ex0,Form.subst0,show lo≠x by omega]

theorem legacyConjSubst {m : Nat} (f : Fin m→L2.Form) (x : Nat) (t : Term) :
    (legacyConjunction m f).subst0 x t=legacyConjunction m (fun i=>(f i).subst0 x t) := by
  induction m with
  | zero=>rfl
  | succ m ih=>simp [legacyConjunction,Form.and,Form.subst0,ih]

theorem legacyRepAtSubst {n : Nat} (p : PR n) (lo X x : Nat) (t : Term)
    (xs : Fin n→Term) (y : Term) (hx : x<lo) :
    (legacyRepAt lo X p xs y).subst0 x t=
      legacyRepAt lo X p (fun i=>(xs i).subst x t) (y.subst x t) := by
  induction p generalizing lo X y with
  | zero=>rfl
  | succ=>rfl
  | proj i=>rfl
  | @comp n m f gs ih jh=>
    rw [legacyRepAt,legacyExVecSubst _ _ _ _ _ hx,legacyRepAt]
    simp only [Form.and,Form.subst0,legacyConjSubst,ih (lo+m) X _ _ (by omega : x<lo+m)]
    have e : (fun i : Fin m=>(Term.var (lo+i.val)).subst x t)=fun i=>Term.var (lo+i.val) := by
      funext i; simp [Term.subst,show lo+i.val≠x by omega]
    rw [e]
    have e' : (fun i : Fin m=>(legacyRepAt (lo+m) X (gs i) xs (Term.var (lo+i.val))).subst0 x t)=
        fun i=>legacyRepAt (lo+m) X (gs i) (fun j=>(xs j).subst x t) (Term.var (lo+i.val)) := by
      funext i
      rw [jh i (lo+m) X _ _ (by omega : x<lo+m)]
      simp [Term.subst,show lo+i.val≠x by omega]
    rw [e']
  | @recN k b s ih jh=>
    simp only [legacyRepAt,Form.and,Form.subst0,show lo≠x by omega,show lo+1≠x by omega,
      show lo+2≠x by omega,ite_false,ih (lo+1) (X+1) _ _ (by omega : x<lo+1),
      jh (lo+3) (X+1) _ _ (by omega : x<lo+3),squarePair,Term.subst]
    have e : (fun i : Fin (k+2)=>(Fin.cases (Term.var (lo+1)) (Fin.cases (Term.var lo) (fun i=>xs i.succ)) i : Term).subst x t)=
        Fin.cases (Term.var (lo+1)) (Fin.cases (Term.var lo) (fun i=>(xs i.succ).subst x t)) := by
      funext i
      cases i using Fin.cases with
      | zero=>simp [Term.subst,show lo+1≠x by omega]
      | succ i=>cases i using Fin.cases with
        | zero=>change (Term.var lo).subst x t=Term.var lo; simp [Term.subst,show lo≠x by omega]
        | succ i=>rfl
    simp [Term.subst,show lo≠x by omega,show lo+1≠x by omega,show lo+2≠x by omega,e]

#print axioms legacyRepAtFreeSet
#print axioms legacyRepAtSubst
end L2Logic.ACA0.Context

