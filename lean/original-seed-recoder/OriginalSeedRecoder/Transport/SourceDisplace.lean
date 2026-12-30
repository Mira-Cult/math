import OriginalSeedRecoder.Transport.SourceCarry

/-! Local equations for the displacement. Each specialization uses the same
    numerical recursion and an explicit quantifier-free test. -/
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


theorem sinkWidth (b z x : M) (en : Normal (scope z)) :
    width (ports (sink b z x)) = width (ports z) ⊕ₚ offset b x := by
  refine carry (fun z i _ => width (ports z) = i) ?_ ?_ x b z (width (ports z)) Z en rfl
  · exact ⟨BoolCode.test (width (ports (F sym))) (F (G sym)),by
      intro u;simp only [omega_quote,BoolCode.test_iff]⟩
  · intro w i _ t _ _ h;rw [widthGrow,h]

theorem sinkScope (b z x : M) (en : Normal (scope z)) :
    scope (sink b z x) = View.chScope (raising Z (offset b x)) (scope z) := by
  have h := carry (fun z i a => scope z = View.chScope (raising Z i) a)
    ⟨BoolCode.test (scope (F sym)) (View.chScope (raising Z (F (G sym))) (G (G sym))),
      by intro u;simp only [raising,omega_quote,BoolCode.test_iff]⟩
    (by intro w i a t _ _ h;rw [scopeGrow,h,Binder.wkScopeStep]) x b z Z (scope z) en en.symm
  rw [addZero] at h;exact h

theorem sinkNormal (b z x : M) (en : Normal (scope z)) : Normal (scope (sink b z x)) := by
  rw [sinkScope _ _ _ en];exact View.normalScope ..

theorem sinkShift (b z x : M) (en : Normal (scope z)) :
    origin b (sink b z x) x = machine.shift (origin b z x) Z (offset b x) := by
  rw [origin,origin,sinkScope _ _ _ en,side,side,← View.chInterp,changeShift]

theorem shiftSlot (b z x : M) (en : Normal (scope z)) (i y : M)
    (hn : machine.normal y) (v : Var (ports z) i y) :
    Var (ports (sink b z x)) i (machine.shift y Z (offset b x)) := by
  have h := carry (fun z j a => Var (ports z) (F a) (machine.shift (G a) Z j))
    ⟨knowsN (ports (F sym)) (F (G (G sym))) (machine.shift (G (G (G sym))) Z (F (G sym))),
      by intro u;simp only [omega_quote,varIff]⟩
    (by intro w j a t _ _ h;rw [portsGrow,← Binder.wkShift];exact h.next _) x b z Z (pairN i y) en
  simp only [fstPair,sndPair,addZero] at h
  apply h;change machine.shift y Z Z = y at hn;rw [hn];exact v

theorem sinkVar (b z x : M) (en : Normal (scope z)) (ok : Clean (ports z))
    (i y : M) (h : Var (ports z) i y) :
    Var (ports (sink b z x)) i (machine.shift y Z (offset b x)) :=
  shiftSlot b z x en i y (h.good ok).1 h

theorem sinkGiven {v d b z x i : M} (en : Normal (scope z))
    (h : Var (ports z) i (origin b z x)) :
    Input v d b z x (fetchAt (ports (sink b z x)) i) := by
  rw [Input,sinkShift _ _ _ en]
  have v' := (shiftSlot b z x en _ _ (originGood en b x).1 h).get (v:=v) (d:=d)
    (B:=nativeB) (D:=ghost (sink b z x))
  exact v'.2.1.symm ▸ v'

theorem sinkNumeric (b z x : M) (en : Normal (scope z))
    (h : Numeric (ghost z) (variableN Z)) :
    Numeric (ghost (sink b z x)) (variableN (offset b x)) := by
  have g := carry (fun z i _ => Numeric (ghost z) (variableN i))
    ⟨numericN (ghost (F sym)) (variableN (F (G sym))),
      by intro u;simp only [omega_quote,numericN_iff]⟩
    (by intro w i _ t _ _ h;rw [ghostGrow,← wkVar];exact numericWeak h O) x b z Z Z en h
  rw [addZero] at g;exact g

#print axioms sinkWidth
#print axioms sinkGiven
#print axioms sinkNumeric
end Relay
end Aperture.PRA.Finite.Expr.Plain
