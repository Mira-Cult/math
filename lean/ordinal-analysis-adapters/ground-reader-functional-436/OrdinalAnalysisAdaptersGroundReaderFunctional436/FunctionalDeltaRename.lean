import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalDeltaIffValid
import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalBridgeEnv
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary

theorem Values.callOne_ext {A : Ty} (xs : List Ty) (a b : Denote (arrows xs A))
    (h : ∀ v,callOne xs a v=callOne xs b v) : a=b := by
  induction xs with
  | nil=>exact h .nil
  | cons x xs ih=>
    funext z
    exact ih (a z) (b z) (fun v=>h (.cons z v))

theorem Values.call_ext (xs ys : List Ty) (a b : Values (ys.map (arrows xs)))
    (h : ∀ v,call xs ys a v=call xs ys b v) : a=b := by
  induction ys with
  | nil=>cases a; cases b; rfl
  | cons y ys ih=>
    cases a with
    | cons a as=>
      cases b with
      | cons b bs=>
        have h1 : a=b:=callOne_ext xs a b (fun v=>congrArg (fun t=>match t with | .cons a _=>a) (h v))
        have h2 : as=bs:=ih as bs (fun v=>congrArg (fun t=>match t with | .cons _ as=>as) (h v))
        cases h1
        cases h2
        rfl

end Ground.Elementary

namespace Ground.Elementary.Functional
open L2Logic.L2

theorem deltaNumberRename {Γ Δ p q} (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Pack Γ (shape (.imp q p)).witness) (r : Ren Γ Δ)
    (f : Nat→Nat) (ρ : DEnv Γ) (δ : DEnv Δ) (h : ∀ {A} (i : Var Γ A),δ (r i)=ρ i) :
    (deltaNumber (a.rename r) (d.rename r) (v.rename r)).den f δ=(deltaNumber a d v).den f ρ := by
  unfold deltaNumber deltaCandidate
  rw [Pack.den_callOne,Pack.den_callOne,impOutExact,impOutExact,Pack.rename_den r v f ρ δ h,
    (a.rename_exact r f ρ δ h).2.1,(d.rename_exact r f ρ δ h).2.1]

theorem deltaTestRename {Γ Δ p q} (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Pack Γ (shape (.imp q p)).witness) (r : Ren Γ Δ)
    (f : Nat→Nat) (ρ : DEnv Γ) (δ : DEnv Δ) (h : ∀ {A} (i : Var Γ A),δ (r i)=ρ i) :
    (deltaTest (a.rename r) (d.rename r) (v.rename r)).den f δ=(deltaTest a d v).den f ρ := by
  change (a.rename r).test.den f δ ((deltaNumber (a.rename r) (d.rename r) (v.rename r)).den f δ)=_
  rw [(a.rename_exact r f ρ δ h).1,deltaNumberRename a d v r f ρ δ h]
  rfl

theorem deltaWitnessRename {Γ Δ p q} (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Pack Γ (shape (.imp q p)).witness) (r : Ren Γ Δ)
    (f : Nat→Nat) (ρ : DEnv Γ) (δ : DEnv Δ) (h : ∀ {A} (i : Var Γ A),δ (r i)=ρ i) :
    (deltaWitness (a.rename r) (d.rename r) (v.rename r)).den f δ=(deltaWitness a d v).den f ρ := by
  unfold deltaWitness
  rw [Pack.den_call,Pack.den_call,(a.rename_exact r f ρ δ h).2.2.2]
  change Values.call [.nat] (shape p).witness (a.synth.den f ρ)
    (.cons (A:=.nat) ((deltaNumber (a.rename r) (d.rename r) (v.rename r)).den f δ) .nil)=_
  rw [deltaNumberRename a d v r f ρ δ h]
  rfl

theorem deltaMemToPRename {Γ Δ p q} (x X : Nat) (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Pack Γ (shape (.imp q p)).witness) (r : Ren Γ Δ)
    (f : Nat→Nat) (ρ : DEnv Γ) (δ : DEnv Δ) (h : ∀ {A} (i : Var Γ A),δ (r i)=ρ i) :
    (deltaMemToP x X (a.rename r) (d.rename r) (v.rename r)).den f δ=(deltaMemToP x X a d v).den f ρ := by
  unfold deltaMemToP
  erw [Pack.den_append,Pack.den_append]
  congr 1
  apply Values.call_ext [] (shape p).witness
  intro z
  cases z
  rw [Pack.abstract_den,Pack.abstract_den]
  exact deltaWitnessRename a d v r f ρ δ h

theorem deltaRejectValueRename {Γ Δ p q} (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Pack Γ (shape (.imp q p)).witness) (u : Pack Γ (shape (.imp p q)).witness)
    (w : Pack Δ (shape p).witness) (r : Ren Γ Δ)
    (f : Nat→Nat) (ρ : DEnv Γ) (δ : DEnv Δ) (h : ∀ {A} (i : Var Γ A),δ (r i)=ρ i) :
    (deltaReject (a.rename r) (d.rename r) (v.rename r) (u.rename r) w).den f δ=
      impChallengeV (u.den f ρ) (w.den f δ)
      (Values.split (shape p).witness (deltaForwardV a d (v.den f ρ) (u.den f ρ) (w.den f δ) f ρ)).2 := by
  rw [deltaRejectExact,Pack.rename_den r u f ρ δ h,Pack.rename_den r v f ρ δ h]
  unfold deltaForwardV SigmaBridge.counter PiBridge.counter PiBridge.answer
  have ah:=a.rename_exact r f ρ δ h
  have dh:=d.rename_exact r f ρ δ h
  rw [ah.2.2.1,dh.2.1,dh.2.2.1,dh.2.2.2]

theorem deltaPToMemAt {Γ p q} (x X : Nat) (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Pack Γ (shape (.imp q p)).witness) (u : Pack Γ (shape (.imp p q)).witness)
    (f : Nat→Nat) (ρ : DEnv Γ) (z : Values ((shape p).witness++[])) :
    Values.call ((shape p).witness++[]) (shape p).counter ((deltaPToMem x X a d v u).den f ρ) z=
      let w:=(Values.split (shape p).witness z).1
      impChallengeV (u.den f ρ) w (Values.split (shape p).witness
        (deltaForwardV a d (v.den f ρ) (u.den f ρ) w f ρ)).2 := by
  let W:=(shape p).witness
  let r : Ren Γ (bindCtx (W++[]) Γ):=liftRen (W++[]) Γ
  let δ : DEnv (bindCtx (W++[]) Γ):=bindEnv (W++[]) ρ z
  let w:=(Pack.split W (Pack.args (W++[]) Γ)).1
  unfold deltaPToMem
  erw [Pack.abstract_den]
  change (deltaReject (a.rename r) (d.rename r) (v.rename r) (u.rename r) w).den f δ=_
  rw [deltaRejectValueRename a d v u w r f ρ δ (fun {_} i=>liftRen_den (W++[]) Γ ρ z i)]
  have ws:=Pack.den_split W f δ (Pack.args (W++[]) Γ)
  rw [Pack.args_den] at ws
  have e : w.den f δ=(Values.split W z).1:=congrArg Prod.fst ws
  rw [e]

theorem deltaPToMemRename {Γ Δ p q} (x X : Nat) (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Pack Γ (shape (.imp q p)).witness) (u : Pack Γ (shape (.imp p q)).witness) (r : Ren Γ Δ)
    (f : Nat→Nat) (ρ : DEnv Γ) (δ : DEnv Δ) (h : ∀ {A} (i : Var Γ A),δ (r i)=ρ i) :
    (deltaPToMem x X (a.rename r) (d.rename r) (v.rename r) (u.rename r)).den f δ=(deltaPToMem x X a d v u).den f ρ := by
  apply Values.call_ext ((shape p).witness++[]) (shape p).counter
  intro z
  erw [deltaPToMemAt,deltaPToMemAt,Pack.rename_den r u f ρ δ h,Pack.rename_den r v f ρ δ h]
  unfold deltaForwardV SigmaBridge.counter PiBridge.counter PiBridge.answer
  have ah:=a.rename_exact r f ρ δ h
  have dh:=d.rename_exact r f ρ δ h
  rw [ah.2.2.1,dh.2.1,dh.2.2.1,dh.2.2.2]

#print axioms deltaTestRename
#print axioms deltaPToMemRename
end Ground.Elementary.Functional
