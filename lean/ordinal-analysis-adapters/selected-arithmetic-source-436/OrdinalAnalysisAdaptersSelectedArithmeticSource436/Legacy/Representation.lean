import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.RecFrame
import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.NamedAt

/-! Full compositional literal ACA0 equivalence of the original
least-closed-set PR representation and the arithmetic beta compiler.
The reserved name blocks are verified fresh. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy
open L2Logic.L2 L2Logic.ACA0.Context
open PALogic.Spec.PA (Term)
open PALogic.PRRepresentation PALogic.Spec.TraceEncoding
open Aperture.Bridge hiding graph
variable {T:Form→Prop}

theorem legacyBetaEqvAt {m:Nat}(p:PR m)(lo X:Nat)(ts:Fin m→Term)(out:Term)
    (ht:∀ i,∀ v∈(ts i).vars,v<lo)(ho:∀ v∈out.vars,v<lo):
    Eqv T (legacyRepAt lo X p ts out) (graph p ts out):=by
  induction p generalizing lo X out with
  | zero =>
    apply Eqv.ofRules
    · intro Δ h;exact eqSymm h
    · intro Δ h;exact eqSymm h
  | succ =>
    apply Eqv.ofRules
    · intro Δ h;exact eqSymm h
    · intro Δ h;exact eqSymm h
  | proj j =>
    apply Eqv.ofRules
    · intro Δ h;exact eqSymm h
    · intro Δ h;exact eqSymm h
  | @comp n m f gs ih jh=>
    let zs:Fin m→Term:=fun i=>.var (lo+i.val)
    have hzs:∀ i,∀ v∈(zs i).vars,v<lo+m:=by
      intro i v hv
      have e:v=lo+i.val:=by simpa [zs,Term.vars] using hv
      have :=i.isLt
      omega
    have hg:∀ i,Eqv T (legacyRepAt (lo+m) X (gs i) ts (zs i)) (graph (gs i) ts (zs i)):=
      fun i=>jh i (lo+m) X ts (zs i) (fun j v hv=>Nat.lt_of_lt_of_le (ht j v hv) (by omega)) (hzs i)
    have hf:Eqv T (legacyRepAt (lo+m) X f zs out) (graph f zs out):=
      ih (lo+m) X zs out hzs (fun v hv=>Nat.lt_of_lt_of_le (ho v hv) (by omega))
    have conj:=legacyConjunctionCongr _ _ hg
    have cc:=conj.trans (conjunctionOfPA (T:=T) (fun i=>compile (gs i) ts (zs i)))
    let P:=PALogic.Spec.PA.Form.and (conjList (List.ofFn fun i=>compile (gs i) ts (zs i))) (compile f zs out)
    have body:Eqv T (.and (legacyConjunction m (fun i=>legacyRepAt (lo+m) X (gs i) ts (zs i))) (legacyRepAt (lo+m) X f zs out)) (ofPA P):=
      cc.and hf
    have h:= (reverseCongr body lo m).trans (legacyExForward lo m (ofPA P))
    rw [quantifyOfPA] at h
    have form:Eqv T (ofPA (quantify lo m P)) (graph (.comp f gs) ts out):=
      Eqv.ofRules (fun _ d=>(compFrameEquiv f gs ts out lo ht ho).mpr d)
        (fun _ d=>(compFrameEquiv f gs ts out lo ht ho).mp d)
    exact h.trans form
  | @recN n b s ih jh=>
    let ts':Fin n→Term:=fun i=>ts i.succ
    let i:=Term.var lo
    let r:=Term.var (lo+1)
    let z:=Term.var (lo+2)
    have ht':∀ j,∀ v∈(ts' j).vars,v<lo:=fun j=>ht j.succ
    have hb:Eqv T (legacyRepAt (lo+1) (X+1) b ts' i) (graph b ts' i):=
      ih (lo+1) (X+1) ts' i (fun j v hv=>Nat.lt_of_lt_of_le (ht' j v hv) (by omega))
        (by
          intro v hv
          have e:v=lo:=by simpa [i,Term.vars] using hv
          omega)
    let us:Fin (n+2)→Term:=Fin.cases r (Fin.cases i ts')
    have hu:∀ j,∀ v∈(us j).vars,v<lo+3:=by
      intro j
      refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun l v hv=>by have :=ht' l v hv;omega) k) j
      · intro v hv
        have e:v=lo+1:=by simpa [us,r,Term.vars] using hv
        omega
      · intro v hv
        change v∈(Term.var lo).vars at hv
        have e:v=lo:=by simpa [Term.vars] using hv
        omega
    have hs:Eqv T (legacyRepAt (lo+3) (X+1) s us z) (graph s us z):=
      jh (lo+3) (X+1) us z hu (by
        intro v hv
        have e:v=lo+2:=by simpa [z,Term.vars] using hv
        omega)
    have base:Eqv T (.all0 lo (.imp (legacyRepAt (lo+1) (X+1) b ts' i) (.mem (squarePair .zero i) X)))
        (namedBase lo X b ts') := (hb.imp (Eqv.refl _)).all0 lo
    have step:Eqv T (.all0 lo (.all0 (lo+1) (.all0 (lo+2) (.imp
      (.and (.mem (squarePair i r) X) (legacyRepAt (lo+3) (X+1) s us z))
      (.mem (squarePair (.succ i) z) X))))) (namedStep lo X s ts'):=
      (((((Eqv.refl _).and hs).imp (Eqv.refl _)).all0 (lo+2)).all0 (lo+1)).all0 lo
    have framed:Eqv T (legacyRepAt lo X (.recN b s) ts out) (namedLeast lo X b s ts' (ts 0) out):=
      (((base.and step).imp (Eqv.refl _)).all1 X)
    have eqargs:(Fin.cases (ts 0) ts':Fin (n+1)→Term)=ts:=by
      funext j;exact Fin.cases rfl (fun _=>rfl) j
    have e:Eqv T (namedLeast lo X b s ts' (ts 0) out) (graph (.recN b s) (Fin.cases (ts 0) ts') out):=
      (leastNamedEqv lo X b s ts' (ts 0) out ht').symm.trans (leastBetaEqv X b s ts' (ts 0) out)
    rw [eqargs] at e
    exact framed.trans e

#print axioms legacyBetaEqvAt
end OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy
