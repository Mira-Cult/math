import OrdinalAnalysisAdaptersPAClockReflection436.PRGraphCompleteComp
import OrdinalAnalysisAdaptersPAClockReflection436.ModelBetaTrace
/-! Exact converse for the original Gödel-beta recursion graph. The
witnesses are the explicit primitive-recursive CRT receipts of
ModelBetaTrace, valid even for nonstandard recursion lengths. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
namespace PALogic.PRRepresentation.Model
open PALogic.Spec.PA PALogic.Spec.TraceEncoding
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.Model.General
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable
local notation "H" => General.Form.holds
local notation "V" => termValueM
local notation "E" => General.Env M

theorem recComplete {n : Nat} {base : PR n} {step : PR (n+2)}
    {cb : (Fin n→Term)→Term→Form} {cs : (Fin (n+2)→Term)→Term→Form}
    (rb : RepresentsComplete (M:=M) base cb) (rs : RepresentsComplete (M:=M) step cs) :
    RepresentsComplete (M:=M) (.recN base step) (recSyntax cb cs) := by
  intro ts out env eq
  let lo:=bound ts out
  let B:=lo+0
  let C:=lo+1
  let I:=lo+2
  let U:=lo+3
  let W:=lo+4
  let rest : Fin n→Term:=fun i=>ts i.succ
  let stepArgs : Fin (n+2)→Term:=Fin.cases (.var U) (Fin.cases (.var I) rest)
  let pb:=cb rest (.var U)
  let ps:=cs stepArgs (.var W)
  let beta0:=betaForm (.var B) (.var C) .zero (.var U)
  let betaI:=betaForm (.var B) (.var C) (.var I) (.var U)
  let betaNext:=betaForm (.var B) (.var C) (.succ (.var I)) (.var W)
  let init:=Form.ex U (.and beta0 pb)
  let move:=Form.bAll I (ts 0) (.ex U (.ex W (.and betaI (.and betaNext ps))))
  let last:=Form.ex I (.ex U (.and (.eq (.var I) (ts 0)) (.and betaI (.eq (.var U) out))))
  change H env (.ex B (.ex C (.and init (.and move last))))
  let xs : Fin n→M := fun i=>V env (rest i)
  let N:=V env (ts 0)
  let r:PR (n+1):=.recN base step
  let b:=betaB r N xs
  let c:=betaC r N xs
  have trace (i:M) (il:i≤ₚN) : betaReadM b c i=Aperture.PRA.eval r (push i xs) :=
    betaTraceExact r N xs i il
  have vec : (fun i=>V env (ts i))=push N xs := by
    funext i; exact Fin.cases rfl (fun _=>rfl) i
  have finalValue : Aperture.PRA.eval r (push N xs)=V env out := by rwa [vec] at eq
  have orig (e:E) (j:Fin (n+1)) (k:Nat) (v:M) :
      V (e.update (lo+k) v) (ts j)=V e (ts j) :=
    valueUpdateHigh e _ lo _ _ (boundArg ts out j) (by omega)
  have origOut (e:E) (k:Nat) (v:M) :
      V (e.update (lo+k) v) out=V e out :=
    valueUpdateHigh e _ lo _ _ (boundOut ts out) (by omega)
  have lo11 : 11<lo := boundEleven ts out
  let e:=(env.update B b).update C c
  have xsE (j:Fin (n+1)) : V e (ts j)=V env (ts j) := by
    change V ((env.update (lo+0) b).update (lo+1) c) (ts j)=_
    rw [orig _ _ 1 _];exact orig _ _ 0 _
  have outE : V e out=V env out := by
    change V ((env.update (lo+0) b).update (lo+1) c) out=_
    rw [origOut _ 1 _];exact origOut _ 0 _
  have eb : e B=b := by simp [e,B,C,General.Env.update,show lo+0≠lo+1 by omega]
  have ec : e C=c := by simp [e,B,C,General.Env.update]
  have hb : 11∉(Term.var B).vars:=by simp [Term.vars,B];omega
  have hc : 11∉(Term.var C).vars:=by simp [Term.vars,C];omega
  have hi : 11∉(Term.var I).vars:=by simp [Term.vars,I];omega
  have hu : 11∉(Term.var U).vars:=by simp [Term.vars,U];omega
  have hw : 11∉(Term.var W).vars:=by simp [Term.vars,W];omega
  let u0 : M:=Aperture.PRA.eval base xs
  have initial : H e init := by
    apply (exH _ _ _).mpr
    refine ⟨u0,(andH _ _ _).mpr ⟨?_,?_⟩⟩
    · apply betaComplete (.var B) (.var C) .zero (.var U) (e.update U u0)
        hb hc (by simp [Term.vars]) hu
      simp only [termValueM,General.Env.update,show B≠U by dsimp [B,U];omega,
        show C≠U by dsimp [C,U];omega,ite_false,ite_true,eb,ec]
      have h:=trace Z (leZ _)
      simpa [r,u0,Equations.recZ] using h
    · apply rb rest (.var U) (e.update U u0)
      have args : (fun j=>V (e.update U u0) (rest j))=xs := by
        funext j
        change V (e.update (lo+3) u0) (ts j.succ)=V env (ts j.succ)
        rw [orig,xsE]
      rw [args]
      change Aperture.PRA.eval base xs=(e.update U u0) U
      simp [General.Env.update,u0]
  have steps : H e move := by
    have fresh : I∉(ts 0).vars:=fun hm=>by have q:=boundArg ts out 0 I hm;unfold I at q;omega
    apply (bAllH _ _ _ e fresh).mpr
    intro i il
    have iN : i<ₚN := by simpa [N,xsE] using il
    let u:=Aperture.PRA.eval r (push i xs)
    let w:=Aperture.PRA.eval r (push (S i) xs)
    apply (exH _ _ _).mpr
    refine ⟨u,(exH _ _ _).mpr ⟨w,(andH _ _ _).mpr ⟨?_,(andH _ _ _).mpr ⟨?_,?_⟩⟩⟩⟩
    · let ee:=((e.update I i).update U u).update W w
      apply betaComplete (.var B) (.var C) (.var I) (.var U) ee hb hc hi hu
      simp only [ee,termValueM,General.Env.update,show B≠I by dsimp [B,I];omega,
        show B≠U by dsimp [B,U];omega,show B≠W by dsimp [B,W];omega,
        show C≠I by dsimp [C,I];omega,show C≠U by dsimp [C,U];omega,show C≠W by dsimp [C,W];omega,
        show I≠U by dsimp [I,U];omega,show I≠W by dsimp [I,W];omega,
        show U≠W by dsimp [U,W];omega,ite_false,ite_true,eb,ec]
      exact trace i (leTrans (leStep _) iN)
    · let ee:=((e.update I i).update U u).update W w
      apply betaComplete (.var B) (.var C) (.succ (.var I)) (.var W) ee hb hc
        (by simpa [Term.vars] using hi) hw
      simp only [ee,termValueM,General.Env.update,show B≠I by dsimp [B,I];omega,
        show B≠U by dsimp [B,U];omega,show B≠W by dsimp [B,W];omega,
        show C≠I by dsimp [C,I];omega,show C≠U by dsimp [C,U];omega,show C≠W by dsimp [C,W];omega,
        show I≠U by dsimp [I,U];omega,show I≠W by dsimp [I,W];omega,
        show U≠W by dsimp [U,W];omega,ite_false,ite_true,eb,ec]
      exact trace (S i) iN
    · let ee:=((e.update I i).update U u).update W w
      apply rs stepArgs (.var W) ee
      have args : (fun j=>V ee (stepArgs j))=push u (push i xs) := by
        funext j;refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun l=>?_) j) j
        · simp [stepArgs,ee,General.Env.update,U,W,termValueM,push]
        · change V ee (.var I)=i
          simp [ee,General.Env.update,I,U,W,termValueM]
        · change V (((e.update (lo+2) i).update (lo+3) u).update (lo+4) w) (ts l.succ)=V env (ts l.succ)
          rw [orig _ _ 4 _,orig _ _ 3 _,orig _ _ 2 _,xsE]
      rw [args]
      change Aperture.PRA.eval step (push u (push i xs))=ee W
      simp only [ee,General.Env.update,ite_true]
      unfold w r u
      rw [Equations.recS]
  have finish : H e last := by
    let u:=V env out
    apply (exH _ _ _).mpr
    refine ⟨N,(exH _ _ _).mpr ⟨u,(andH _ _ _).mpr ⟨?_,(andH _ _ _).mpr ⟨?_,?_⟩⟩⟩⟩
    · change ((e.update I N).update U u) I=V ((e.update (lo+2) N).update (lo+3) u) (ts 0)
      rw [orig _ _ 3 _,orig _ _ 2 _,xsE]
      simp [General.Env.update,I,U,N]
    · apply betaComplete (.var B) (.var C) (.var I) (.var U) ((e.update I N).update U u) hb hc hi hu
      simp only [termValueM,General.Env.update,show B≠I by dsimp [B,I];omega,
        show B≠U by dsimp [B,U];omega,show C≠I by dsimp [C,I];omega,
        show C≠U by dsimp [C,U];omega,show I≠U by dsimp [I,U];omega,
        ite_false,ite_true,eb,ec]
      exact (trace N (leR _)).trans finalValue
    · change ((e.update I N).update U u) U=V ((e.update (lo+2) N).update (lo+3) u) out
      rw [origOut _ 3 _,origOut _ 2 _,outE]
      simp [General.Env.update,u]
  exact (exH _ _ _).mpr ⟨b,(exH _ _ _).mpr ⟨c,(andH _ _ _).mpr
    ⟨initial,(andH _ _ _).mpr ⟨steps,finish⟩⟩⟩⟩

#print axioms recComplete
end PALogic.PRRepresentation.Model
