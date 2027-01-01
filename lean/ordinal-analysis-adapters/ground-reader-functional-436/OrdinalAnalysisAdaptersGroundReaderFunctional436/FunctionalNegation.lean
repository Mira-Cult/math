import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalHypothesis
/-! Negative conclusion and contradiction rules use the literal
negative-formula matrix, not a classical oracle. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
namespace Ground.Elementary.Functional
open L2Logic.L2

theorem bottomFalse (e : DEnvS) (w : Values (shape Form.bot).witness)
    (c : Values (shape Form.bot).counter) : ¬ holds e Form.bot w c := by
  cases w
  cases c
  simp [Form.bot,holds,shape,negShape,Values.call,PALogic.Spec.PA.Term.eval]

def botPack (Γ : List Ty) : Pack Γ (shape Form.bot).counter := .nil
def botVal : Values (shape Form.bot).counter := .nil

theorem botPack_den {Γ : List Ty} (f : Nat→Nat) (ρ : DEnv Γ) : (botPack Γ).den f ρ=botVal := rfl

def negOut {Γ ps p} (d : SequentCode Γ (p::ps) Form.bot) (x : Pack Γ (contextWitness ps)) :
    Pack Γ (shape (.neg p)).witness :=
  let W:=(shape p).witness
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  Pack.abstract W Γ (Pack.split (shape p).counter
    ((d.rename r).requestAt ((Pack.args W Γ).append (x.rename r)) (botPack (bindCtx W Γ)))).1

def negReq {Γ ps p} (d : SequentCode Γ (p::ps) Form.bot) (x : Pack Γ (contextWitness ps))
    (u : Pack Γ (shape p).witness) : Pack Γ (contextCounter ps) :=
  (Pack.split (shape p).counter (d.requestAt (u.append x) (botPack Γ))).2

theorem negOutExact {Γ ps p} (d : SequentCode Γ (p::ps) Form.bot) (x : Pack Γ (contextWitness ps))
    (f : Nat→Nat) (ρ : DEnv Γ) (u : Values (shape p).witness) :
    Values.call (shape p).witness (shape p).counter ((negOut d x).den f ρ) u =
      (Values.split (shape p).counter (d.requestValue f ρ (u.append (x.den f ρ)) botVal)).1 := by
  let W:=(shape p).witness
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  let δ : DEnv (bindCtx W Γ):=bindEnv W ρ u
  let z:=(d.rename r).requestAt ((Pack.args W Γ).append (x.rename r)) (botPack (bindCtx W Γ))
  change Values.call W (shape p).counter
    ((Pack.abstract W Γ (Pack.split (shape p).counter z).1).den f ρ) u=_
  rw [Pack.abstract_den]
  have sp:=Pack.den_split (shape p).counter f δ z
  have eq : (Pack.split (shape p).counter z).1.den f δ=(Values.split (shape p).counter (z.den f δ)).1 :=
    congrArg Prod.fst sp
  change (Pack.split (shape p).counter z).1.den f δ=_
  rw [eq]
  unfold z
  rw [SequentCode.requestAtExact,botPack_den,Pack.den_append,Pack.args_den,Pack.rename_den,SequentCode.requestRename]
  · intro A i
    exact liftRen_den W Γ ρ u i
  · intro A i
    exact liftRen_den W Γ ρ u i

theorem negReqExact {Γ ps p} (d : SequentCode Γ (p::ps) Form.bot) (x : Pack Γ (contextWitness ps))
    (u : Pack Γ (shape p).witness) (f : Nat→Nat) (ρ : DEnv Γ) :
    (negReq d x u).den f ρ =
      (Values.split (shape p).counter (d.requestValue f ρ (u.den f ρ |>.append (x.den f ρ)) botVal)).2 := by
  let z:=d.requestAt (u.append x) (botPack Γ)
  have sp:=Pack.den_split (shape p).counter f ρ z
  have eq : (Pack.split (shape p).counter z).2.den f ρ=(Values.split (shape p).counter (z.den f ρ)).2 :=
    congrArg Prod.snd sp
  change (Pack.split (shape p).counter z).2.den f ρ=_
  rw [eq]
  unfold z
  rw [SequentCode.requestAtExact,botPack_den,Pack.den_append]

def SequentCode.negI {Γ ps p} (d : SequentCode Γ (p::ps) Form.bot) : SequentCode Γ ps (.neg p) :=
  let X:=contextWitness ps
  let W:=(shape p).witness
  let r : Ren Γ (bindCtx X Γ):=liftRen X Γ
  let s : Ren Γ (bindCtx (X++W) Γ):=liftRen (X++W) Γ
  let args:=Pack.args (X++W) Γ
  let xu:=Pack.split X args
  ⟨Pack.abstract X Γ (negOut (d.rename r) (Pack.args X Γ)),
    Pack.abstract (X++W) Γ (negReq (d.rename s) xu.1 xu.2)⟩

theorem SequentCode.negI_valid {Γ ps p} (d : SequentCode Γ (p::ps) Form.bot) (e : Env Γ)
    (h : d.Valid e) : d.negI.Valid e := by
  intro f ρ x u hctx
  simp only [shape,negShape] at u
  let X:=contextWitness ps
  let W:=(shape p).witness
  let r : Ren Γ (bindCtx X Γ):=liftRen X Γ
  let s : Ren Γ (bindCtx (X++W) Γ):=liftRen (X++W) Γ
  let args:=Pack.args (X++W) Γ
  let xu:=Pack.split X args
  let δ : DEnv (bindCtx (X++W) Γ):=bindEnv (X++W) ρ (x.append u)
  have spl:=Pack.den_split X f δ args
  rw [Pack.args_den] at spl
  have spl' := spl.trans (Values.split_append x u)
  have wx : xu.1.den f δ=x:=congrArg Prod.fst spl'
  have wu : xu.2.den f δ=u:=congrArg Prod.snd spl'
  change contextHolds (e.den f ρ) ps x
    (Values.call (X++W) (contextCounter ps)
      ((Pack.abstract (X++W) Γ (negReq (d.rename s) xu.1 xu.2)).den f ρ) (x.append u)) at hctx
  rw [Pack.abstract_den] at hctx
  change contextHolds (e.den f ρ) ps x ((negReq (d.rename s) xu.1 xu.2).den f δ) at hctx
  rw [negReqExact,wu,wx,d.requestRename s f ρ δ (fun {_} i=>liftRen_den (X++W) Γ ρ (x.append u) i)] at hctx
  change ¬holds (e.den f ρ) p u
    (Values.call W (shape p).counter
      (Values.call X (shape (.neg p)).witness
        ((Pack.abstract X Γ (negOut (d.rename r) (Pack.args X Γ))).den f ρ) x) u)
  rw [Pack.abstract_den]
  change ¬holds (e.den f ρ) p u
    (Values.call W (shape p).counter
      ((negOut (d.rename r) (Pack.args X Γ)).den f (bindEnv X ρ x)) u)
  rw [negOutExact,Pack.args_den,d.requestRename r f ρ (bindEnv X ρ x)
    (fun {_} i=>liftRen_den X Γ ρ x i)]
  intro hp
  let req:=d.requestValue f ρ (u.append x) botVal
  have both : contextHolds (e.den f ρ) (p::ps) (u.append x) req := by
    have sp:=Values.append_split (shape p).counter req
    rw [←sp,contextHolds_cons]
    exact ⟨hp,hctx⟩
  exact bottomFalse _ _ _ (h f ρ _ _ both)

#print axioms SequentCode.negI
#print axioms SequentCode.negI_valid
end Ground.Elementary.Functional
