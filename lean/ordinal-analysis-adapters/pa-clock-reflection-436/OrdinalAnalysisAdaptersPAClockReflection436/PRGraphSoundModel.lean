import OrdinalAnalysisAdaptersPAClockReflection436.PRGraphSoundModelComp
/-! Soundness of the original beta-based PR graph formulas in every
PRA model by quantifier-free induction on the true PR remainder row. -/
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

theorem recSound {n : Nat} {base : PR n} {step : PR (n+2)}
    {cb : (Fin n→Term)→Term→Form} {cs : (Fin (n+2)→Term)→Term→Form}
    (rb : RepresentsSound (M:=M) base cb) (rs : RepresentsSound (M:=M) step cs) :
    RepresentsSound (M:=M) (.recN base step) (recSyntax cb cs) := by
  intro ts out env h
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
  change H env (.ex B (.ex C (.and init (.and move last)))) at h
  simp only [exH,andH] at h
  obtain ⟨b,c,hi,hm,hl⟩:=h
  let e := (env.update B b).update C c
  have orig (e:E) (j:Fin (n+1)) (k:Nat) (v:M) :
      V (e.update (lo+k) v) (ts j)=V e (ts j) :=
    valueUpdateHigh e _ lo _ _ (boundArg ts out j) (by omega)
  have origOut (e:E) (k:Nat) (v:M) :
      V (e.update (lo+k) v) out=V e out :=
    valueUpdateHigh e _ lo _ _ (boundOut ts out) (by omega)
  have lo11 : 11<lo := boundEleven ts out
  let xs : Fin n→M := fun i=>V env (rest i)
  let N:=V env (ts 0)
  have xsE (j:Fin (n+1)) : V e (ts j)=V env (ts j) := by
    change V ((env.update (lo+0) b).update (lo+1) c) (ts j)=_
    rw [orig _ _ 1 _];exact orig _ _ 0 _
  have outE : V e out=V env out := by
    change V ((env.update (lo+0) b).update (lo+1) c) out=_
    rw [origOut _ 1 _];exact origOut _ 0 _
  have eb : e B=b := by simp [e,B,C,General.Env.update,show lo+0≠lo+1 by omega]
  have ec : e C=c := by simp [e,B,C,General.Env.update]
  have start : betaReadM b c Z=Aperture.PRA.eval base xs := by
    have hi' : ∃ u : M,H (e.update U u) beta0 ∧ H (e.update U u) pb := by
      change H e (Form.ex U (.and beta0 pb)) at hi
      simpa only [exH,andH] using hi
    obtain ⟨u,hbeta,hbase⟩:=hi'
    have hr := betaSound (.var B) (.var C) .zero (.var U) (e.update U u)
      (by simp [Term.vars,B];omega) (by simp [Term.vars,C];omega) (by simp [Term.vars])
      (by simp [Term.vars,U];omega) hbeta
    simp only [termValueM,General.Env.update,show B≠U by dsimp [B,U];omega,
      show C≠U by dsimp [C,U];omega,ite_false,ite_true,eb,ec] at hr
    have hbase' := rb rest (.var U) (e.update U u) hbase
    have ve : (fun j=>V (e.update U u) (rest j))=xs := by
      funext j;change V (e.update (lo+3) u) (ts j.succ)=V env (ts j.succ)
      rw [orig,xsE]
    rw [ve] at hbase'
    change Aperture.PRA.eval base xs=(e.update U u) U at hbase'
    simp only [General.Env.update,ite_true] at hbase'
    exact hr.trans hbase'.symm
  have advance : ∀ i,i<ₚ N→∃ u v, betaReadM b c i=u ∧ betaReadM b c (S i)=v ∧ Aperture.PRA.eval step (push u (push i xs))=v := by
    intro i il
    have fresh : I∉(ts 0).vars := fun hm=>by have q:=boundArg ts out 0 I hm;unfold I at q;omega
    have hbound : i<ₚ V e (ts 0) := by rw [xsE];exact il
    have hbody := (bAllH _ _ _ e fresh).mp hm i hbound
    have hbdy : ∃ u v : M,H (((e.update I i).update U u).update W v) betaI ∧
        H (((e.update I i).update U u).update W v) betaNext ∧ H (((e.update I i).update U u).update W v) ps := by
      change H (e.update I i) (Form.ex U (.ex W (.and betaI (.and betaNext ps)))) at hbody
      simpa only [exH,andH] using hbody
    obtain ⟨u,v,hbeta,hbetan,hs⟩:=hbdy
    let ee:=((e.update I i).update U u).update W v
    have h1:=betaSound (.var B) (.var C) (.var I) (.var U) ee
      (by simp [Term.vars,B];omega) (by simp [Term.vars,C];omega)
      (by simp [Term.vars,I];omega) (by simp [Term.vars,U];omega) hbeta
    have h2:=betaSound (.var B) (.var C) (.succ (.var I)) (.var W) ee
      (by simp [Term.vars,B];omega) (by simp [Term.vars,C];omega)
      (by simp [Term.vars,I];omega) (by simp [Term.vars,W];omega) hbetan
    simp only [ee,termValueM,General.Env.update,show B≠I by dsimp [B,I];omega,
      show B≠U by dsimp [B,U];omega,show B≠W by dsimp [B,W];omega,
      show C≠I by dsimp [C,I];omega,show C≠U by dsimp [C,U];omega,show C≠W by dsimp [C,W];omega,
      show I≠U by dsimp [I,U];omega,show I≠W by dsimp [I,W];omega,
      show U≠W by dsimp [U,W];omega,ite_false,ite_true,eb,ec] at h1 h2
    have stepEq:=rs stepArgs (.var W) ee hs
    have args : (fun j=>V ee (stepArgs j))=push u (push i xs) := by
      funext j;refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun l=>?_) j) j
      · simp [stepArgs,ee,General.Env.update,U,W,termValueM,push]
      · change V ee (.var I)=i
        simp [ee,General.Env.update,I,U,W,termValueM]
      · change V (((e.update (lo+2) i).update (lo+3) u).update (lo+4) v) (ts l.succ)=V env (ts l.succ)
        rw [orig _ _ 4 _,orig _ _ 3 _,orig _ _ 2 _,xsE]
    rw [args] at stepEq
    change Aperture.PRA.eval step (push u (push i xs))=ee W at stepEq
    simp only [ee,General.Env.update,ite_true] at stepEq
    exact ⟨u,v,h1,h2,stepEq⟩
  have final : betaReadM b c N=V env out := by
    have hlast : ∃ i u : M,H ((e.update I i).update U u) (.eq (.var I) (ts 0)) ∧
      H ((e.update I i).update U u) betaI ∧ H ((e.update I i).update U u) (.eq (.var U) out) := by
      change H e last at hl
      unfold last at hl
      simpa only [exH,andH] using hl
    obtain ⟨i,u,he,hbeta,hy⟩:=hlast
    have he' : i=N := by
      change ((e.update I i).update U u) I=V ((e.update (lo+2) i).update (lo+3) u) (ts 0) at he
      rw [orig _ _ 3 _,orig _ _ 2 _,xsE] at he
      simp [General.Env.update,I,U,N] at he ⊢
      exact he
    have hu : u=V env out := by
      change ((e.update I i).update U u) U=V ((e.update (lo+2) i).update (lo+3) u) out at hy
      rw [origOut _ 3 _,origOut _ 2 _,outE] at hy
      simpa [General.Env.update] using hy
    have h1:=betaSound (.var B) (.var C) (.var I) (.var U) ((e.update I i).update U u)
      (by simp [Term.vars,B];omega) (by simp [Term.vars,C];omega)
      (by simp [Term.vars,I];omega) (by simp [Term.vars,U];omega) hbeta
    simp only [termValueM,General.Env.update,show B≠I by dsimp [B,I];omega,
      show B≠U by dsimp [B,U];omega,show C≠I by dsimp [C,I];omega,
      show C≠U by dsimp [C,U];omega,show I≠U by dsimp [I,U];omega,
      ite_false,ite_true,eb,ec] at h1
    rw [he',hu] at h1
    exact h1
  change Aperture.PRA.eval (.recN base step) (fun i=>V env (ts i))=V env out
  have vec : (fun i=>V env (ts i))=push N xs := by
    funext i;exact Fin.cases rfl (fun _=>rfl) i
  rw [vec]
  exact betaRecSound base step xs N b c _ start advance final

theorem compileSoundM {n : Nat} (p : PR n) : RepresentsSound (M:=M) p (compile p) := by
  induction p with
  | zero=>intro ts out env h;rw [Equations.zero];exact h
  | succ=>
    intro ts out env h
    have e : (fun i=>V env (ts i))=push (V env (ts 0)) Fin.elim0 := by
      funext i;exact Fin.cases rfl (fun j=>j.elim0) i
    rw [e];exact h
  | proj i=>intro ts out env h;rw [Equations.proj];exact h
  | comp f args ih jh=>exact compSound ih jh
  | recN base step ih jh=>exact recSound ih jh

#print axioms compileSoundM
end PALogic.PRRepresentation.Model
