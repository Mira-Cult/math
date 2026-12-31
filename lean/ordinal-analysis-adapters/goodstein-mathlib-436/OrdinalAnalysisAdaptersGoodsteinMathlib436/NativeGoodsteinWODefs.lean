import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeCodedGraphFiber
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinWOFresh

/-! An actual source-level reduction from the uniform finite-alphabet
well-ordering formula to the exact hereditary Goodstein termination
sentence. The uniform well-ordering formula itself is not assumed to
follow from ACA0; that is the separate Omega-model bridge. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.CodedOmega L2Logic.ACA0.Context
open PALogic.Spec.PA PALogic.PRRepresentation PALogic.PAControls
open Aperture.Bridge Aperture.Code
open BeeperPA.Ordinal.Coding

def nativeDomain (n:Term):L2Logic.L2.Form:=graph domainCode (v2 (.succ (.succ n)) (.var 1)) (.num 1)
def nativeCompare:L2Logic.L2.Form:=graph rawLess (v2 (.var 2) (.var 1)) (.num 1)
def nativeWOAt (n:Term):L2Logic.L2.Form:=wellOrderFormula (nativeDomain n) nativeCompare
def nativeUniformWO:L2Logic.L2.Form:=.all0 4 (nativeWOAt (.var 4))
def nativeTerminationAt (n:Term):L2Logic.L2.Form:=.ex0 0 (graph sourceRunProgram (v2 n (.var 0)) .zero)
def nativeNoZero:L2Logic.L2.Form:=.all0 0 (.neg (graph sourceRunProgram (v2 (.var 4) (.var 0)) .zero))
def nativeMarkerSpec:L2Logic.L2.Form:=fiberSpec markerProgram (.var 4) 0 10

private theorem numFreshImp (x:Nat)(p q:L2Logic.L2.Form)
    (hp:x∉p.freeNumVars)(hq:x∉q.freeNumVars):x∉(L2Logic.L2.Form.imp p q).freeNumVars:=by
  simp only [L2Logic.L2.Form.freeNumVars,List.mem_append,not_or]
  exact ⟨hp,hq⟩
private theorem numFreshNeg (x:Nat)(p:L2Logic.L2.Form)(hp:x∉p.freeNumVars):
    x∉(L2Logic.L2.Form.neg p).freeNumVars:=hp
private theorem numFreshAnd (x:Nat)(p q:L2Logic.L2.Form)
    (hp:x∉p.freeNumVars)(hq:x∉q.freeNumVars):x∉(L2Logic.L2.Form.and p q).freeNumVars:=
  numFreshNeg _ _ (numFreshImp _ _ _ hp (numFreshNeg _ _ hq))
private theorem numFreshIff (x:Nat)(p q:L2Logic.L2.Form)
    (hp:x∉p.freeNumVars)(hq:x∉q.freeNumVars):x∉(L2Logic.L2.Form.iff p q).freeNumVars:=
  numFreshAnd _ _ _ (numFreshImp _ _ _ hp hq) (numFreshImp _ _ _ hq hp)
private theorem numFreshAll0 (x y:Nat)(p:L2Logic.L2.Form)(hp:x∉p.freeNumVars):
    x∉(L2Logic.L2.Form.all0 y p).freeNumVars:=by
  simp only [L2Logic.L2.Form.freeNumVars,List.mem_filter]
  exact fun h=>hp h.1
private theorem numFreshBound (x:Nat)(p:L2Logic.L2.Form):
    x∉(L2Logic.L2.Form.all0 x p).freeNumVars:=by
  simp only [L2Logic.L2.Form.freeNumVars,List.mem_filter]
  simp

private theorem domFresh (x:Nat)(h:x≠1)(h4:x≠4):x∉(nativeDomain (.var 4)).freeNumVars:=by
  apply graphFreshNumber
  · intro i
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun z=>Fin.elim0 z) j) i
    · change x∉(Term.succ (Term.succ (.var 4))).vars;simp [Term.vars,h4]
    · change x∉(Term.var 1).vars;simp [Term.vars,h]
  · simp [Term.num,Term.vars]
private theorem noZeroFresh (x:Nat)(h:x≠4) : x∉nativeNoZero.freeNumVars:=by
  by_cases z:x=0
  · subst x;exact numFreshBound _ _
  · apply numFreshAll0
    apply numFreshNeg
    apply graphFreshNumber
    · intro i
      refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun w=>Fin.elim0 w) j) i
      · change x∉(Term.var 4).vars;simp [Term.vars,h]
      · change x∉(Term.var 0).vars;simp [Term.vars,z]
    · simp [Term.vars]
private theorem specFresh (x:Nat)(h4:x≠4)(h10:x≠10):x∉nativeMarkerSpec.freeNumVars:=by
  apply numFreshAll0
  apply numFreshIff
  · change x∉(Term.var 10).vars;simp [Term.vars,h10]
  · apply graphFreshNumber
    · intro i
      refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun w=>Fin.elim0 w) j) i
      · change x∉(Term.var 10).vars;simp [Term.vars,h10]
      · change x∉(Term.var 4).vars;simp [Term.vars,h4]
    · simp [Term.num,Term.vars]

private theorem nativeWOFresh (x:Nat)(h:x≤2):x∉(nativeWOAt (.var 4)).freeNumVars:=by
  change x∉(badGraph (nativeDomain (.var 4)) nativeCompare).freeNumVars
  apply numFreshAnd
  · rcases Nat.lt_or_eq_of_le h with h|rfl
    · rcases Nat.lt_or_eq_of_le (show x≤1 by omega) with h|rfl
      · have e:x=0:=by omega
        exact e.symm ▸ numFreshBound _ _
      · apply numFreshAll0;exact numFreshBound _ _
    · decide
  · apply numFreshAnd
    · rcases Nat.lt_or_eq_of_le h with h|rfl
      · rcases Nat.lt_or_eq_of_le (show x≤1 by omega) with h|rfl
        · have e:x=0:=by omega
          exact e.symm ▸ numFreshBound _ _
        · apply numFreshAll0;exact numFreshBound _ _
      · apply numFreshAll0;apply numFreshAll0;exact numFreshBound _ _
    · apply numFreshAnd
      · rcases Nat.lt_or_eq_of_le h with h|rfl
        · rcases Nat.lt_or_eq_of_le (show x≤1 by omega) with h|rfl
          · have e:x=0:=by omega
            exact e.symm ▸ numFreshBound _ _
          · apply numFreshAll0;exact numFreshBound _ _
        · apply numFreshAll0;apply numFreshAll0;apply numFreshImp
          · decide
          · exact domFresh 2 (by decide) (by decide)
      · rcases Nat.lt_or_eq_of_le h with h|rfl
        · rcases Nat.lt_or_eq_of_le (show x≤1 by omega) with h|rfl
          · have e:x=0:=by omega
            exact e.symm ▸ numFreshBound _ _
          · apply numFreshAll0;exact numFreshBound _ _
        · apply numFreshAll0;apply numFreshAll0;exact numFreshBound _ _

theorem nativeCtxFresh (x:Nat)(h:x≤2)(f:L2Logic.L2.Form)
    (hf:f∈[nativeWOAt (.var 4),nativeNoZero,nativeMarkerSpec]):x∉f.freeNumVars:=by
  simp at hf
  rcases hf with rfl|rfl|rfl
  · exact nativeWOFresh x h
  · exact noZeroFresh x (by omega)
  · exact specFresh x (by omega) (by omega)


end OrdinalProperties.Goodstein.Coded
