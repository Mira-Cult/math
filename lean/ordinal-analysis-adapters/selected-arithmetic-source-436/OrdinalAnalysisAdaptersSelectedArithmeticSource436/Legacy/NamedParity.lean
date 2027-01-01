import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.NamedRoster
import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.NamedWO

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000
namespace ArithmeticCalculusL2.Named
open ArithmeticCalculusL2.Scoped L2Logic.L2 L2Logic.ACA0.Context
open PALogic.Spec.PA (Term)
open Aperture.Bridge
variable {n r : Nat}

theorem namedLegacyParity {k : Nat} (p : PR k) (lo X : Nat)
    (xs : Fin k→Term) (y : Term) (ρ : Nat→N n) (σ : Nat→Fin r)
    (hx : ∀ i v, v∈(xs i).vars→v<lo) (hy : ∀ v, v∈y.vars→v<lo) :
    formula ρ σ (legacyRepAt lo X p xs y)=
      (legacyScopedRep (r:=r) p (fun i=>number ρ (xs i)) (number ρ y)).normalize := by
  induction p generalizing n r lo X y with
  | zero | succ | proj=>rfl
  | @comp k m f gs ih jh=>
    let env:=numUpVec lo m ρ
    let vs : Fin m→Term:=fun i=>.var (lo+i.val)
    let vN : Fin m→N (n+m):=fun i=>.atN ⟨i.val,by omega⟩
    have old : (fun i=>number env (xs i))=fun i=>legacyShift m (number ρ (xs i)) := by
      funext i;exact numberUpVecOld _ _ _ _ (hx i)
    have new : (fun i=>number env (vs i))=vN := by
      funext i;exact numUpVecNew _ _ _ i
    have out : number env y=legacyShift m (number ρ y) := numberUpVecOld _ _ _ _ hy
    have child (i : Fin m) :
        formula env σ (legacyRepAt (lo+m) X (gs i) xs (vs i)) =
        (legacyScopedRep (r:=r) (gs i) (fun j=>legacyShift m (number ρ (xs j))) (vN i)).normalize := by
      have h := jh i (lo+m) X xs (vs i) env σ
        (fun j v hv=>by have :=hx j v hv;omega)
        (fun v hv=>by simp [vs,Term.vars] at hv;omega)
      rwa [old,show number env (vs i)=vN i from congrFun new i] at h
    have last : formula env σ (legacyRepAt (lo+m) X f vs y)=
        (legacyScopedRep (r:=r) f vN (legacyShift m (number ρ y))).normalize := by
      have h := ih (lo+m) X vs y env σ
        (fun i v hv=>by simp [vs,Term.vars] at hv;omega)
        (fun v hv=>by have :=hy v hv;omega)
      rwa [new,out] at h
    simp only [legacyRepAt,namedExVector,Form.and,formula,namedConjunction,legacyScopedRep,
      scopedExNormalize,F.normalize,scopedConjNormalize]
    rw [show (fun i=>formula env σ (legacyRepAt (lo+m) X (gs i) xs (vs i)))=
      (fun i=>(legacyScopedRep (r:=r) (gs i) (fun j=>legacyShift m (number ρ (xs j))) (vN i)).normalize)
      from funext child,last]
  | @recN k b s ih jh=>
    let ρ0:=numUp ρ lo
    let ρ1:=numUp ρ0 (lo+1)
    let ρ2:=numUp ρ1 (lo+2)
    let σ0:=setUp σ X
    let rest : Fin k→Term:=fun j=>xs j.succ
    let args : Fin (k+2)→Term:=Fin.cases (.var (lo+1)) (Fin.cases (.var lo) rest)
    have baseOut : number ρ0 (.var lo)=N.atN 0 := by simp [ρ0,number,numUp,putName]
    have old1 (t : Term) (h : ∀ v∈t.vars,v<lo) :
        number ρ0 t=(number ρ t).num := numberUpFresh _ _ _ (fun e=>by have :=h lo e;omega)
    have baseArgs : (fun j=>number ρ0 (rest j))=fun j=>(number ρ (xs j.succ)).num := by
      funext j;exact old1 _ (hx j.succ)
    have iEq : number ρ2 (.var lo)=N.atN 2 := by
      simp [ρ2,ρ1,ρ0,number,numUp,putName,show lo≠lo+2 by omega,show lo≠lo+1 by omega,N.num,shift,N.run]
    have rEq : number ρ2 (.var (lo+1))=N.atN 1 := by
      simp [ρ2,ρ1,number,numUp,putName,show lo+1≠lo+2 by omega,N.num,shift,N.run]
    have zEq : number ρ2 (.var (lo+2))=N.atN 0 := by simp [ρ2,number,numUp,putName]
    have old3 (t : Term) (h : ∀ v∈t.vars,v<lo) :
        number ρ2 t=legacyShift 3 (number ρ t) := by
      have e1 : lo+1∉t.vars := fun e=>by have :=h _ e;omega
      have e2 : lo+2∉t.vars := fun e=>by have :=h _ e;omega
      change number (numUp ρ1 (lo+2)) t = _
      rw [numberUpFresh _ _ _ e2,show ρ1=numUp ρ0 (lo+1) from rfl,numberUpFresh _ _ _ e1,old1 t h]
      rfl
    have stepArgs : (fun j=>number ρ2 (args j))=
        Fin.cases (N.atN 1) (Fin.cases (N.atN 2) (fun j=>legacyShift 3 (number ρ (xs j.succ)))) := by
      funext j
      cases j using Fin.cases with
      | zero=>exact rEq
      | succ j=>cases j using Fin.cases with
        | zero=>exact iEq
        | succ j=>exact old3 _ (hx j.succ)
    have base : formula ρ0 σ0 (legacyRepAt (lo+1) (X+1) b rest (.var lo)) =
        (legacyScopedRep (r:=r+1) b (fun j=>(number ρ (xs j.succ)).num) (.atN 0)).normalize := by
      have h := ih (lo+1) (X+1) rest (.var lo) ρ0 σ0
        (fun j v hv=>by have :=hx j.succ v hv;omega)
        (fun v hv=>by simp [Term.vars] at hv;omega)
      rwa [baseArgs,baseOut] at h
    have step : formula ρ2 σ0 (legacyRepAt (lo+3) (X+1) s args (.var (lo+2))) =
        (legacyScopedRep (r:=r+1) s (Fin.cases (N.atN 1) (Fin.cases (N.atN 2)
          (fun j=>legacyShift 3 (number ρ (xs j.succ))))) (.atN 0)).normalize := by
      have harg : ∀ j v,v∈(args j).vars→v<lo+3 := by
        intro j v hv
        cases j using Fin.cases with
        | zero=>simp [args,Term.vars] at hv;omega
        | succ j=>cases j using Fin.cases with
          | zero=>have e : args (Fin.succ 0)=Term.var lo:=rfl
                  rw [e] at hv; simp [Term.vars] at hv;omega
          | succ j=>exact Nat.lt_trans (hx j.succ v hv) (by omega)
      have h := jh (lo+3) (X+1) args (.var (lo+2)) ρ2 σ0 harg
        (fun v hv=>by simp [Term.vars] at hv;omega)
      rwa [stepArgs,zEq] at h
    simp only [legacyRepAt,legacyScopedRep,Form.and,formula,F.normalize,squarePairNamed,legacyScopedGraph,
      number]
    rw [base,step]
    have sx : setUp σ X X=0 := by simp [setUp,putName]
    rw [sx]
    change _ = _
    simp [ρ0,ρ1,ρ2,numUp,putName,show lo≠lo+2 by omega,show lo≠lo+1 by omega,
      show lo+1≠lo+2 by omega,N.num,shift,N.run]

#print axioms namedLegacyParity
end ArithmeticCalculusL2.Named

