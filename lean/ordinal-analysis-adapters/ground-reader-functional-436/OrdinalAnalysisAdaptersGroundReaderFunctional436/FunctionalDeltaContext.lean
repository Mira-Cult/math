import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalDeltaExistential
import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalInductionSource
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2

abbrev deltaPremises (x : Nat) (p q : Form) := [deltaFor x p q,deltaFor x q p]

def deltaContextRows {Γ p q} (e : Env Γ) (x X : Nat) (hp : RCA0.SigmaOne p) (hq : RCA0.PiOne q) :
    DeltaRows (bindCtx (contextWitness (deltaPremises x p q)) Γ) p q x X :=
  let W:=contextWitness (deltaPremises x p q)
  let U:=shape (deltaFor x p q)
  let V:=shape (deltaFor x q p)
  let a:=Pack.split U.witness (Pack.args W Γ)
  let b:=Pack.split V.witness a.2
  deltaRows (e.rename (liftRen W Γ)) x X hp hq a.1 b.1

def deltaContextCode {Γ p q} (e : Env Γ) (x X : Nat) (hp : RCA0.SigmaOne p) (hq : RCA0.PiOne q) :
    SequentCode Γ (deltaPremises x p q) (deltaGoal x X p) :=
  let W:=contextWitness (deltaPremises x p q)
  let C:=deltaExC x X p
  let d:=deltaContextRows e x X hp hq
  let r : Ren (bindCtx W Γ) (bindCtx C (bindCtx W Γ)):=liftRen C (bindCtx W Γ)
  let req:=deltaExRequestAt (d.rename r) (Pack.args C (bindCtx W Γ))
  ⟨Pack.abstract W Γ (deltaExOut d),
    Pack.abstract (W++C) Γ (req.recontext (bindCtx_append W C Γ).symm)⟩

theorem deltaContextCode_valid {Γ p q} (e : Env Γ) (x X : Nat) (hp : RCA0.SigmaOne p) (hq : RCA0.PiOne q)
    (fp : X∉p.freeSetVars) (fq : X∉q.freeSetVars) :
    (deltaContextCode e x X hp hq).Valid e := by
  intro f ρ w c h
  let W:=contextWitness (deltaPremises x p q)
  let C:=deltaExC x X p
  let U:=shape (deltaFor x p q)
  let V:=shape (deltaFor x q p)
  let δ : DEnv (bindCtx W Γ):=bindEnv W ρ w
  let a:=Pack.split U.witness (Pack.args W Γ)
  let b:=Pack.split V.witness a.2
  let e':=e.rename (liftRen W Γ)
  let d:=deltaRows e' x X hp hq a.1 b.1
  let r : Ren (bindCtx W Γ) (bindCtx C (bindCtx W Γ)):=liftRen C (bindCtx W Γ)
  let req:=deltaExRequestAt (d.rename r) (Pack.args C (bindCtx W Γ))
  have reqEq : (deltaContextCode e x X hp hq).requestValue f ρ w c =
      Values.call C (contextCounter (deltaPremises x p q)) ((deltaExRequest d).den f δ) c := by
    change Values.call (W++C) (contextCounter (deltaPremises x p q))
      ((Pack.abstract (W++C) Γ (req.recontext (bindCtx_append W C Γ).symm)).den f ρ) (w.append c)=_
    erw [Pack.abstract_append_den]
    unfold deltaExRequest
    rw [Pack.abstract_den]
  have wEq : w=(a.1.den f δ).append ((b.1.den f δ).append .nil) := by
    have hh:=Pack.den_split U.witness f δ (Pack.args W Γ)
    have gg:=Pack.den_split V.witness f δ a.2
    have w0 : (Pack.args W Γ).den f δ=w:=Pack.args_den W Γ f ρ w
    erw [w0] at hh
    have h1 : a.1.den f δ=(Values.split U.witness w).1:=congrArg Prod.fst hh
    have h2 : a.2.den f δ=(Values.split U.witness w).2:=congrArg Prod.snd hh
    have h3 : b.1.den f δ=(Values.split V.witness (a.2.den f δ)).1:=congrArg Prod.fst gg
    have h4 : b.2.den f δ=(Values.split V.witness (a.2.den f δ)).2:=congrArg Prod.snd gg
    have nilEq : b.2.den f δ=Values.nil:=by cases b.2; rfl
    rw [h1,h3,←nilEq,h4,Values.append_split,h2,Values.append_split]
  have eEq : e'.den f δ=e.den f ρ:=Env.rename_den e (liftRen W Γ) f ρ δ
    (fun {_} i=>liftRen_den W Γ ρ w i)
  have h' : contextHolds (e'.den f δ) [deltaFor x p q,deltaFor x q p]
      ((a.1.den f δ).append ((b.1.den f δ).append .nil))
      (Values.call C (contextCounter [deltaFor x p q,deltaFor x q p]) ((deltaExRequest d).den f δ) c) := by
    erw [eEq,←wEq,←reqEq]
    exact h
  have ok:=deltaEx_valid e' x X hp hq fp fq a.1 b.1 f δ c h'
  change holds (e.den f ρ) (deltaGoal x X p)
    (Values.call W (shape (deltaGoal x X p)).witness ((Pack.abstract W Γ (deltaExOut d)).den f ρ) w) c
  rw [Pack.abstract_den]
  rw [eEq] at ok
  exact ok

#print axioms deltaContextCode_valid
end Ground.Elementary.Functional
