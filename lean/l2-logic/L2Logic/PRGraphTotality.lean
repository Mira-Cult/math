import L2Logic.PRRecFinal
import L2Logic.ArithmeticalRelations

/-! Uniform object-level totality of the existing all-arity
primitive-recursive graph compiler. The primitive recursion case uses
literal arithmetic induction and the checked Gödel-beta extension,
and the final stage substitution permits harmless shadowed binders. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge LogicCommon.Hilbert
variable {T : L2.Form→Prop}

namespace RecFrame
theorem fullAtTerm (F : RecFrame) (ready : F.Ready)
    (y : Nat) (N : Term) (yn : y<F.lo) (yN : y∉N.vars)
    (yb : y∉F.initial.freeNumVars) (ys : y∉F.step.freeNumVars)
    (nlo : ∀ v∈N.vars,v<F.lo)
    (initialTotal : D T [] (.ex0 F.U F.initial))
    (stepTotal : D T [] (.all0 F.I (.all0 F.U (.ex0 F.V F.step)))) :
    D T [] (.ex0 y (F.full N (.var y))) := by
  let used:=F.witnessAvoid++F.initial.freeNumVars++F.step.freeNumVars++[y]
  let x:=freshVar used
  have f : x∉used:=freshVar_not_mem used
  have stage : F.StageFresh x:=⟨fun h=>f (by simp [used,h]),fun h=>f (by simp [used,h]),
    fun h=>f (by simp [used,h])⟩
  have xy : x≠y:=fun h=>f (by simp [used,h])
  have clean:=witnessVar F stage.1
  have d:=allStages F ready stage initialTotal stepTotal
  have atK := fullAtStage ready clean yn (by simp [Term.vars,Ne.symm xy]) yb ys (all0Self d)
  let p:=L2.Form.ex0 y (F.full (.var x) (.var y))
  have all : D T [] (.all0 x p):=gen0 atK (by simp)
  have no (a : Nat) (h : F.lo≤a) : a∉N.vars := by
    intro e; have :=nlo a e; omega
  have noB' := no F.B (by simp [B])
  have noC' := no F.C (by simp [C])
  have noI' := no F.I (by simp [I])
  have noU' := no F.U (by simp [U])
  have noV' := no F.V (by simp [V])
  have xB := noB clean.1
  have xC := noC clean.1
  have xI := noI clean.1
  have xU := noU clean.1
  have xV := noV clean.1
  have x11 := no11 clean.1
  have pB : F.B≠x:=by simpa [Term.vars] using xB
  have pC : F.C≠x:=by simpa [Term.vars] using xC
  have pI : F.I≠x:=by simpa [Term.vars] using xI
  have pU : F.U≠x:=by simpa [Term.vars] using xU
  have pV : F.V≠x:=by simpa [Term.vars] using xV
  have p11 : x≠11:=Ne.symm (by simpa [Term.vars] using x11)
  have fβ0 := betaNoFree (x:=x) (b:=.var F.B) (c:=.var F.C) (i:=.zero) (r:=.var F.U)
    (by simp [Term.vars,Ne.symm pB]) (by simp [Term.vars,Ne.symm pC])
    (by simp [Term.vars]) (by simp [Term.vars,Ne.symm pU])
  have fβ1 := betaNoFree (x:=x) (b:=.var F.B) (c:=.var F.C) (i:=.var F.I) (r:=.var F.U)
    (by simp [Term.vars,Ne.symm pB]) (by simp [Term.vars,Ne.symm pC])
    (by simp [Term.vars,Ne.symm pI]) (by simp [Term.vars,Ne.symm pU])
  have fβ2 := betaNoFree (x:=x) (b:=.var F.B) (c:=.var F.C) (i:=.succ (.var F.I)) (r:=.var F.V)
    (by simp [Term.vars,Ne.symm pB]) (by simp [Term.vars,Ne.symm pC])
    (by simp [Term.vars,Ne.symm pI]) (by simp [Term.vars,Ne.symm pV])
  have safe : WeakSafe x N p := by
    simp [p,full,fullBody,init,initBody,moves,move,moveBody,last,L2.Form.ex0,L2.Form.and,WeakSafe,
      yN,noB',noC',noI',noU',noV',weakOfFresh _ _ _ stage.2.1,weakOfFresh _ _ _ stage.2.2,
      weakOfFresh _ _ _ fβ0,weakOfFresh _ _ _ fβ1,weakOfFresh _ _ _ fβ2]
  have h:=all0ElimWeak all N safe
  have sub : p.subst0 x N=.ex0 y (F.full N (.var y)) := by
    simp only [p,full,L2.Form.ex0,L2.Form.subst0,ite_eq_right (Ne.symm xy),
      ite_eq_right pB,ite_eq_right pC,
      fullSubst F _ _ _ _ _ _ p11 (Ne.symm pI) (Ne.symm pU) (Ne.symm pV) stage.2.1 stage.2.2,
      Term.subst,ite_true]
  rwa [sub] at h

end RecFrame

theorem totalRec {m : Nat}
    {cb : (Fin m→Term)→Term→PALogic.Spec.PA.Form}
    {cs : (Fin (m+2)→Term)→Term→PALogic.Spec.PA.Form}
    (tb : GraphTotal T cb) (ts' : GraphTotal T cs)
    (sb : GraphScope cb) (ss : GraphScope cs)
    (ab : ∀ args out, IsArith (ofPA (cb args out)))
    (as' : ∀ args out, IsArith (ofPA (cs args out))) :
    GraphTotal T (recSyntax cb cs) := by
  intro ts y fy
  let out:=Term.var y
  let lo:=bound ts out
  let rest : Fin m→Term:=fun i=>ts i.succ
  let stepArgs : Fin (m+2)→Term:=Fin.cases (.var (lo+3)) (Fin.cases (.var (lo+2)) rest)
  let F : RecFrame:=⟨lo,ofPA (cb rest (.var (lo+3))),ofPA (cs stepArgs (.var (lo+4)))⟩
  have lo11 : 11<lo:=boundEleven ts out
  have ylo : y<lo:=boundOut ts out y (by simp [out,Term.vars])
  have nlo : ∀ v∈(ts 0).vars,v<lo:=boundArg ts out 0
  have lowRest (x : Nat) (h : lo≤x) (i : Fin m) : x∉(rest i).vars := by
    intro mem
    have :=boundArg ts out i.succ x mem
    omega
  have lowStep (x : Nat) (h : lo≤x) (ni : x≠lo+2) (nu : x≠lo+3) (i : Fin (m+2)) : x∉(stepArgs i).vars := by
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>?_ ) j) i
    · simp [stepArgs,Term.vars,nu]
    · change x∉(Term.var (lo+2)).vars
      simp [Term.vars,ni]
    · exact lowRest x h k
  have iniFresh (x : Nat) (h : lo≤x) (nu : x≠lo+3) : x∉F.initial.freeNumVars :=
    graphFreeFresh sb rest (.var (lo+3)) x (lowRest x h) (by simp [Term.vars,nu])
  have stepFresh (x : Nat) (h : lo≤x) (ni : x≠lo+2) (nu : x≠lo+3) (nv : x≠lo+4) :
      x∉F.step.freeNumVars :=
    graphFreeFresh ss stepArgs (.var (lo+4)) x (lowStep x h ni nu) (by simp [Term.vars,nv])
  have ready : F.Ready := by
    refine ⟨lo11,?_,?_,?_,?_,?_,?_,ab _ _,as' _ _⟩
    · exact iniFresh lo (by omega) (by omega)
    · exact iniFresh (lo+1) (by omega) (by omega)
    · exact iniFresh (lo+2) (by omega) (by omega)
    · exact iniFresh (lo+4) (by omega) (by omega)
    · exact stepFresh lo (by omega) (by omega) (by omega) (by omega)
    · exact stepFresh (lo+1) (by omega) (by omega) (by omega) (by omega)
  have initialTotal : D T [] (.ex0 F.U F.initial):=tb rest (lo+3) (lowRest _ (by omega))
  have stepTotal : D T [] (.all0 F.I (.all0 F.U (.ex0 F.V F.step))) := by
    apply gen0
    · apply gen0
      · exact ts' stepArgs (lo+4) (lowStep _ (by omega) (by omega) (by omega))
      · simp
    · simp
  have yb : y∉F.initial.freeNumVars :=
    graphFreeFresh sb rest (.var (lo+3)) y (fun i=>fy i.succ) (by simp [Term.vars]; omega)
  have ys : y∉F.step.freeNumVars := by
    apply graphFreeFresh ss stepArgs (.var (lo+4)) y
    · intro i
      refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>?_) j) i
      · simp [stepArgs,Term.vars]; omega
      · change y∉(Term.var (lo+2)).vars
        simp [Term.vars]; omega
      · exact fy k.succ
    · simp [Term.vars]; omega
  exact F.fullAtTerm ready y (ts 0) ylo (fy 0) yb ys nlo initialTotal stepTotal

/-- Uniform totality, in the original ACA0 calculus, of every all-arity
primitive-recursive graph compiled by the published PA syntax. -/
theorem compileTotal {m : Nat} (p : PR m) : GraphTotal T (compile p) := by
  induction p with
  | zero => exact totalZero _
  | succ => exact totalSucc
  | proj i=>exact totalProj i
  | comp f args ih jh=>exact totalComp ih jh (fun i=>compileScope (args i))
  | recN b s ih jh=>
    exact totalRec ih jh (compileScope b) (compileScope s)
      (fun _ _=>L2Logic.CodedOmega.Arithmetic.ofPA_arith _) (fun _ _=>L2Logic.CodedOmega.Arithmetic.ofPA_arith _)

#print axioms compileTotal
end L2Logic.ACA0.Context
