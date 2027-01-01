import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalDeltaRename
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic.L2

abbrev PointConjunction (Γ : List Ty) (p : Form) (x X : Nat) :=
  SequentCode Γ [.imp (memberAt x X) p,.imp p (memberAt x X)] (Form.iff (memberAt x X) p)

theorem deltaIffOutRename {Γ Δ p q} (x X : Nat) (code : PointConjunction Γ p x X)
    (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Pack Γ (shape (.imp q p)).witness) (u : Pack Γ (shape (.imp p q)).witness) (r : Ren Γ Δ)
    (f : Nat→Nat) (ρ : DEnv Γ) (δ : DEnv Δ) (h : ∀ {A} (i : Var Γ A),δ (r i)=ρ i) :
    (deltaIffOut x X (code.rename r) (a.rename r) (d.rename r) (v.rename r) (u.rename r)).den f δ=
      (deltaIffOut x X code a d v u).den f ρ := by
  unfold deltaIffOut
  erw [SequentCode.outAtExact,SequentCode.outAtExact,SequentCode.outRename _ r f ρ δ h]
  apply congrArg (code.outValue f ρ)
  have lr:=Pack.den_append f δ (deltaMemToP x X (a.rename r) (d.rename r) (v.rename r))
    ((deltaPToMem x X (a.rename r) (d.rename r) (v.rename r) (u.rename r)).append .nil)
  have rr:=Pack.den_append f ρ (deltaMemToP x X a d v) ((deltaPToMem x X a d v u).append .nil)
  rw [lr,rr]
  rw [deltaMemToPRename x X a d v r f ρ δ h]
  have ls:=Pack.den_append f δ (deltaPToMem x X (a.rename r) (d.rename r) (v.rename r) (u.rename r)) Pack.nil
  have rs:=Pack.den_append f ρ (deltaPToMem x X a d v u) Pack.nil
  rw [ls,rs,deltaPToMemRename x X a d v u r f ρ δ h]
  rfl

def deltaPointRequest {Γ p q} (x X : Nat) (code : PointConjunction Γ p x X)
    (a : SigmaBridge Γ p) (d : PiBridge Γ q)
    (v : Pack Γ (shape (.imp q p)).witness) (u : Pack Γ (shape (.imp p q)).witness) :
    Pack Γ ((shape (.imp p q)).counter.map (arrows (shape (Form.iff (memberAt x X) p)).counter)) :=
  let C:=(shape (Form.iff (memberAt x X) p)).counter
  let r : Ren Γ (bindCtx C Γ):=liftRen C Γ
  let ar:=a.rename r
  let dr:=d.rename r
  let vr:=v.rename r
  let ur:=u.rename r
  let w:=deltaIffChallenge x X (code.rename r) ar dr vr ur (Pack.args C Γ)
  Pack.abstract C Γ (deltaForwardChallenge ar dr vr ur w)

theorem deltaPoint_valid {Γ p q} (x X : Nat) (e : Env Γ) (code : PointConjunction Γ p x X)
    (sound : code.Valid e) (a : SigmaBridge Γ p) (d : PiBridge Γ q) (ha : a.Valid e) (hd : d.Valid e)
    (v : Pack Γ (shape (.imp q p)).witness) (u : Pack Γ (shape (.imp p q)).witness)
    (f : Nat→Nat) (ρ : DEnv Γ) (c : Values (shape (Form.iff (memberAt x X) p)).counter)
    (val : (e.den f ρ).set X ((e.den f ρ).num x)=(deltaTest a d v).den f ρ)
    (back : holds (e.den f ρ) (.imp q p) (v.den f ρ) ((deltaBackChallenge a d v).den f ρ))
    (forward : holds (e.den f ρ) (.imp p q) (u.den f ρ)
      (Values.call (shape (Form.iff (memberAt x X) p)).counter (shape (.imp p q)).counter
        ((deltaPointRequest x X code a d v u).den f ρ) c)) :
    holds (e.den f ρ) (Form.iff (memberAt x X) p) ((deltaIffOut x X code a d v u).den f ρ) c := by
  let C:=(shape (Form.iff (memberAt x X) p)).counter
  let r : Ren Γ (bindCtx C Γ):=liftRen C Γ
  let δ : DEnv (bindCtx C Γ):=bindEnv C ρ c
  have eq : ∀ {A} (i : Var Γ A),δ (r i)=ρ i:=fun i=>liftRen_den C Γ ρ c i
  let ar:=a.rename r
  let dr:=d.rename r
  let vr:=v.rename r
  let ur:=u.rename r
  let cr:=code.rename r
  let w:=deltaIffChallenge x X cr ar dr vr ur (Pack.args C Γ)
  have er:=Env.rename_den e r f ρ δ eq
  have ev:=Pack.rename_den r v f ρ δ eq
  have eu:=Pack.rename_den r u f ρ δ eq
  have val' : ((e.rename r).den f δ).set X (((e.rename r).den f δ).num x)=(deltaTest ar dr vr).den f δ := by
    unfold ar dr vr
    rw [er,deltaTestRename a d v r f ρ δ eq]
    exact val
  have back' : holds ((e.rename r).den f δ) (.imp q p) (vr.den f δ)
      ((deltaBackChallenge ar dr vr).den f δ) := by
    unfold ar dr vr
    rw [er,ev,deltaBackwardExact]
    rw [deltaBackwardExact] at back
    unfold deltaBackwardV SigmaBridge.counter at *
    rw [ev,(d.rename_exact r f ρ δ eq).2.1,(a.rename_exact r f ρ δ eq).2.2.1]
    exact back
  unfold deltaPointRequest at forward
  rw [Pack.abstract_den] at forward
  have forward' : holds ((e.rename r).den f δ) (.imp p q) (ur.den f δ)
      ((deltaForwardChallenge ar dr vr ur w).den f δ) := by
    unfold ur
    rw [er,eu]
    exact forward
  have result:=deltaIff_valid x X (e.rename r) cr (code.validRename e sound r) ar dr
    (a.rename_valid e ha r) (d.rename_valid e hd r) vr ur (Pack.args C Γ) f δ val' back' forward'
  unfold cr ar dr vr ur at result
  rw [er,deltaIffOutRename x X code a d v u r f ρ δ eq,Pack.args_den] at result
  exact result

#print axioms deltaPoint_valid
end Ground.Elementary.Functional
