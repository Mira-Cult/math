import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalDeltaPoint
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic.L2

def deltaBackwardV {Γ p q} (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Values (shape (.imp q p)).witness) (f : Nat→Nat) (ρ : DEnv Γ) :
    Values (shape (.imp q p)).counter :=
  let z:=d.canonical.den f ρ
  z.append (a.counter f ρ (impOutV v z))

def deltaForwardV {Γ p q} (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Values (shape (.imp q p)).witness) (u : Values (shape (.imp p q)).witness)
    (w : Values (shape p).witness) (f : Nat→Nat) (ρ : DEnv Γ) :
    Values (shape (.imp p q)).counter :=
  let z:=d.canonical.den f ρ
  let c:=a.counter f ρ (impOutV v z)
  let k:=d.answer f ρ (impChallengeV v z c)
  w.append (d.counter f ρ k (impOutV u w))

theorem deltaBackwardExact {Γ p q} (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Pack Γ (shape (.imp q p)).witness) (f : Nat→Nat) (ρ : DEnv Γ) :
    (deltaBackChallenge a d v).den f ρ=deltaBackwardV a d (v.den f ρ) f ρ := by
  unfold deltaBackChallenge deltaBackwardV deltaCandidate SigmaBridge.counter
  erw [Pack.den_append,Pack.den_call,impOutExact]

theorem deltaForwardExact {Γ p q} (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Pack Γ (shape (.imp q p)).witness) (u : Pack Γ (shape (.imp p q)).witness)
    (w : Pack Γ (shape p).witness) (f : Nat→Nat) (ρ : DEnv Γ) :
    (deltaForwardChallenge a d v u w).den f ρ=deltaForwardV a d (v.den f ρ) (u.den f ρ) (w.den f ρ) f ρ := by
  unfold deltaForwardChallenge deltaForwardV PiBridge.counter
  erw [Pack.den_append,Pack.den_call]
  change (w.den f ρ).append (Values.call (.nat::(shape q).witness) (shape q).counter
    (d.refute.den f ρ) (.cons (A:=.nat) ((deltaRefuteNumber a d v).den f ρ) ((impOut u w).den f ρ)))=_
  unfold deltaRefuteNumber PiBridge.answer SigmaBridge.counter deltaCandidate
  rw [Pack.den_callOne,impChallengeExact,Pack.den_call,impOutExact,impOutExact]

theorem deltaRejectExact {Γ p q} (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Pack Γ (shape (.imp q p)).witness) (u : Pack Γ (shape (.imp p q)).witness)
    (w : Pack Γ (shape p).witness) (f : Nat→Nat) (ρ : DEnv Γ) :
    (deltaReject a d v u w).den f ρ=impChallengeV (u.den f ρ) (w.den f ρ)
      (Values.split (shape p).witness (deltaForwardV a d (v.den f ρ) (u.den f ρ) (w.den f ρ) f ρ)).2 := by
  unfold deltaReject
  rw [impChallengeExact]
  have h:=Pack.den_split (shape p).witness f ρ (deltaForwardChallenge a d v u w)
  erw [deltaForwardExact] at h
  exact congrArg (impChallengeV (u.den f ρ) (w.den f ρ)) (congrArg Prod.snd h)

theorem deltaRejectRename {Γ Δ p q} (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Pack Γ (shape (.imp q p)).witness) (u : Pack Γ (shape (.imp p q)).witness)
    (w : Pack Γ (shape p).witness) (w' : Pack Δ (shape p).witness)
    (r : Ren Γ Δ) (f : Nat→Nat) (ρ : DEnv Γ) (δ : DEnv Δ)
    (h : ∀ {A} (i : Var Γ A),δ (r i)=ρ i) (hw : w'.den f δ=w.den f ρ) :
    (deltaReject (a.rename r) (d.rename r) (v.rename r) (u.rename r) w').den f δ=
      (deltaReject a d v u w).den f ρ := by
  rw [deltaRejectExact,deltaRejectExact,Pack.rename_den r u f ρ δ h,Pack.rename_den r v f ρ δ h,hw]
  unfold deltaForwardV SigmaBridge.counter PiBridge.counter PiBridge.answer
  have ah:=a.rename_exact r f ρ δ h
  have dh:=d.rename_exact r f ρ δ h
  rw [ah.2.2.1,dh.2.1,dh.2.2.1,dh.2.2.2]

#print axioms deltaRejectRename
end Ground.Elementary.Functional
