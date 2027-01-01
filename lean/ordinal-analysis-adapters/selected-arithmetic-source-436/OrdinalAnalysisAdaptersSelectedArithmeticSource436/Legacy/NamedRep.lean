import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.SquarePair
import GradedClocks.Internal.ApertureFormula

/-! Named L2 syntax of the actual original least-closed-set PR graph.
This is not the arithmetic beta representation. -/
set_option autoImplicit false
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls
open Aperture.Bridge

def legacyBound {n : Nat} (xs : Fin n→Term) (y : Term) : Nat :=
  freshVar (y.vars ++ (List.ofFn xs).flatMap Term.vars)

theorem legacyBoundOut {n : Nat} (xs : Fin n→Term) (y : Term) {x : Nat}
    (h : x ∈ y.vars) : x<legacyBound xs y := by
  unfold legacyBound freshVar
  have le := le_maxVar (List.mem_append_left ((List.ofFn xs).flatMap Term.vars) h)
  omega

theorem legacyBoundArg {n : Nat} (xs : Fin n→Term) (y : Term) (i : Fin n) {x : Nat}
    (h : x ∈ (xs i).vars) : x<legacyBound xs y := by
  unfold legacyBound freshVar
  have hi : xs i∈List.ofFn xs:=by simp
  have hm : x∈(List.ofFn xs).flatMap Term.vars := List.mem_flatMap.mpr ⟨xs i,hi,h⟩
  have le := le_maxVar (List.mem_append_right y.vars hm)
  omega

def legacyExVec (lo : Nat) : Nat→L2.Form→L2.Form
  | 0,p=>p
  | m+1,p=>legacyExVec (lo+1) m (.ex0 lo p)

def legacyConjunction : (n : Nat)→(Fin n→L2.Form)→L2.Form
  | 0,_=>.neg .bot
  | n+1,f=>.and (f 0) (legacyConjunction n (fun i=>f i.succ))

def legacyRep : {n : Nat} → PR n → (Fin n→Term)→Term→L2.Form
  | _,.zero,_,y=>.eq y .zero
  | _,.succ,xs,y=>.eq y (.succ (xs 0))
  | _,.proj i,xs,y=>.eq y (xs i)
  | _,.comp (m:=m) f gs,xs,y=>
    let lo:=legacyBound xs y
    let vs : Fin m→Term:=fun i=>.var (lo+i.val)
    legacyExVec lo m (.and (legacyConjunction m (fun i=>legacyRep (gs i) xs (vs i)))
      (legacyRep f vs y))
  | _,.recN b s,xs,y=>
    let lo:=legacyBound xs y
    let rest:=fun i=>xs i.succ
    let i:=Term.var lo
    let r:=Term.var (lo+1)
    let z:=Term.var (lo+2)
    let base:=L2.Form.all0 lo (.imp (legacyRep b rest i) (.mem (squarePair .zero i) 0))
    let step:=L2.Form.all0 lo (.all0 (lo+1) (.all0 (lo+2) (.imp
      (.and (.mem (squarePair i r) 0) (legacyRep s (Fin.cases r (Fin.cases i rest)) z))
      (.mem (squarePair (.succ i) z) 0))))
    .all1 0 (.imp (.and base step) (.mem (squarePair (xs 0) y) 0))

end L2Logic.ACA0.Context

