import NativeInstantiatedSubstitution
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

theorem tmSubGenView (s k b u d e : Q B) (hu : Canon .term u)
    (hs : TmSubN s (ctor2 k b 3) u d e) :
    ∃ w, Canon .term w ∧ u = ctor2 k w 3 ∧ TmSubN s b w d (Aperture.PRA.S e) := by
  rcases tmSubView _ _ _ _ _ hs with ⟨ht,_,_,_⟩|⟨ht,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,ht',h1,h2⟩|⟨ht,_,_,_⟩|⟨ht,_,_⟩
  all_goals rw [ctor2Tag] at ht
  all_goals have eq := litInj (a:=3) ht
  all_goals try omega
  obtain ⟨_,cw,eq⟩ := canonGenFields u hu ht'
  rw [ctor2Left] at h1
  rw [ctor2Right] at h2
  exact ⟨_,cw,eq.trans (by rw [h1]),h2⟩

theorem tmSubSpecView (s f a u d e : Q B) (hu : Canon .term u)
    (hs : TmSubN s (ctor2 f a 4) u d e) :
    ∃ w, Canon .term w ∧ u = ctor2 w a 4 ∧ TmSubN s f w d e := by
  rcases tmSubView _ _ _ _ _ hs with ⟨ht,_,_,_⟩|⟨ht,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,ht',h1,h2⟩|⟨ht,_,_⟩
  all_goals rw [ctor2Tag] at ht
  all_goals have eq := litInj (a:=4) ht
  all_goals try omega
  obtain ⟨cw,_,eq⟩ := canonSpecFields u hu ht'
  rw [ctor2Right] at h1
  rw [ctor2Left] at h2
  exact ⟨_,cw,eq.trans (by rw [h1]),h2⟩

theorem tmSubAskView (s f u d e : Q B) (hu : Canon .term u)
    (hs : TmSubN s (askN f) u d e) :
    ∃ w, Canon .term w ∧ u = askN w ∧ TmSubN s f w d e := by
  rcases tmSubView _ _ _ _ _ hs with ⟨ht,_,_,_⟩|⟨ht,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,ht',h⟩
  all_goals rw [(askShape f).1] at ht
  all_goals have eq := litInj (a:=5) ht
  all_goals try omega
  obtain ⟨cw,eq⟩ := canonAskFields u hu ht'
  rw [(askShape f).2] at h
  exact ⟨_,cw,eq,h⟩

/-- Every valid canonical source substitution of a fixed term instance
is exactly the instance with the binder environment extended. The
inserted code may be an arbitrary nonstandard internal closed value. -/
theorem tmInstSub (ρ σ : Nat → Q B) (hσ : TmEnv σ) (v : Q B)
    (hv : TmClosed v Aperture.PRA.Z Aperture.PRA.Z) (t : NativeLongAsk.Term)
    (d e : Nat) (u : Q B) (hu : Canon .term u)
    (hs : TmSubN v (tmInst ρ σ (d+1) e t) u (Aperture.PRA.lit d) (Aperture.PRA.lit e)) :
    u = tmInst ρ (extendEnv v σ) d e t := by
  induction t generalizing d e u with
  | var i =>
    simp only [tmInst] at hs ⊢
    by_cases h : i<d
    · rw [ite_eq_left h,show (if i<d+1 then varN (Aperture.PRA.lit i) else σ (i-(d+1))) = varN (Aperture.PRA.lit i) from ite_eq_left (by omega)] at *
      exact tmSubVarBelow _ _ _ _ _ (litModelLt i d h) hu hs
    · rw [ite_eq_right h]
      by_cases eq : i=d
      · subst i
        rw [ite_eq_left (by omega : d<d+1)] at hs
        rw [Nat.sub_self]
        exact closedSubVarHit _ _ _ _ hv hu hs
      · have h' : ¬ i<d+1 := by omega
        rw [ite_eq_right h'] at hs
        have hdiff : i-d = (i-(d+1))+1 := by omega
        rw [hdiff]
        exact ((hσ _).2.2.1 _ (zeroLe _) _ _ _ hu hs).symm
  | lam a b hb =>
    change TmSubN v (ctor2 _ _ 1) u (Aperture.PRA.lit d) (Aperture.PRA.lit e) at hs
    obtain ⟨w,cw,eq,hw⟩ := tmSubLamView _ _ _ _ _ _ hu hs
    rw [eq,hb (d+1) e _ cw hw]
    rfl
  | app a b ha hb =>
    change TmSubN v (appN _ _) u (Aperture.PRA.lit d) (Aperture.PRA.lit e) at hs
    obtain ⟨x,y,cx,cy,eq,hx,hy⟩ := tmSubAppView _ _ _ _ _ _ hu hs
    rw [eq,ha _ _ _ cx hx,hb _ _ _ cy hy]
    rfl
  | gen k b hb =>
    change TmSubN v (ctor2 _ _ 3) u (Aperture.PRA.lit d) (Aperture.PRA.lit e) at hs
    obtain ⟨w,cw,eq,hw⟩ := tmSubGenView _ _ _ _ _ _ hu hs
    rw [eq,hb d (e+1) _ cw hw]
    rfl
  | spec f a hf =>
    change TmSubN v (ctor2 _ _ 4) u (Aperture.PRA.lit d) (Aperture.PRA.lit e) at hs
    obtain ⟨w,cw,eq,hw⟩ := tmSubSpecView _ _ _ _ _ _ hu hs
    rw [eq,hf _ _ _ cw hw]
    rfl
  | ask f hf =>
    change TmSubN v (askN _) u (Aperture.PRA.lit d) (Aperture.PRA.lit e) at hs
    obtain ⟨w,cw,eq,hw⟩ := tmSubAskView _ _ _ _ _ hu hs
    rw [eq,hf _ _ _ cw hw]
    rfl

theorem tmTySubGenView (s k b u e : Q B) (hu : Canon .term u)
    (hs : TmTySubN s (ctor2 k b 3) u e) :
    ∃ w, Canon .term w ∧ u = ctor2 k w 3 ∧ TmTySubN s b w (Aperture.PRA.S e) := by
  rcases tmTySubView _ _ _ _ hs with ⟨ht,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,ht',h1,h2⟩|⟨ht,_,_,_⟩|⟨ht,_,_⟩
  all_goals rw [ctor2Tag] at ht
  all_goals have eq := litInj (a:=3) ht
  all_goals try omega
  obtain ⟨_,cw,eq⟩ := canonGenFields u hu ht'
  rw [ctor2Left] at h1
  rw [ctor2Right] at h2
  exact ⟨_,cw,eq.trans (by rw [h1]),h2⟩

theorem tmTySubSpecView (s f a u e : Q B) (hu : Canon .term u)
    (hs : TmTySubN s (ctor2 f a 4) u e) :
    ∃ v w, Canon .term v ∧ Canon .ty w ∧ u = ctor2 v w 4 ∧ TmTySubN s f v e ∧ TySubN s a w e := by
  rcases tmTySubView _ _ _ _ hs with ⟨ht,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,ht',h1,h2⟩|⟨ht,_,_⟩
  all_goals rw [ctor2Tag] at ht
  all_goals have eq := litInj (a:=4) ht
  all_goals try omega
  obtain ⟨cv,cw,eq⟩ := canonSpecFields u hu ht'
  rw [ctor2Left] at h1
  rw [ctor2Right] at h2
  exact ⟨_,_,cv,cw,eq,h1,h2⟩

theorem tmTySubAskView (s f u e : Q B) (hu : Canon .term u)
    (hs : TmTySubN s (askN f) u e) :
    ∃ w, Canon .term w ∧ u = askN w ∧ TmTySubN s f w e := by
  rcases tmTySubView _ _ _ _ hs with ⟨ht,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,ht',h⟩
  all_goals rw [(askShape f).1] at ht
  all_goals have eq := litInj (a:=5) ht
  all_goals try omega
  obtain ⟨cw,eq⟩ := canonAskFields u hu ht'
  rw [(askShape f).2] at h
  exact ⟨_,cw,eq,h⟩

theorem tmInstTySub (ρ σ : Nat → Q B) (hρ : TyEnv ρ) (hσ : TmEnv σ) (v : Q B)
    (hv : TyClosed v Aperture.PRA.Z) (t : NativeLongAsk.Term)
    (d e : Nat) (u : Q B) (hu : Canon .term u)
    (hs : TmTySubN v (tmInst ρ σ d (e+1) t) u (Aperture.PRA.lit e)) :
    u = tmInst (extendEnv v ρ) σ d e t := by
  induction t generalizing d e u with
  | var i =>
    simp only [tmInst] at hs ⊢
    by_cases h : i<d
    · rw [ite_eq_left h] at hs ⊢
      exact tmTySubVarFixed _ _ _ _ hu hs
    · rw [ite_eq_right h] at hs ⊢
      exact ((hσ _).2.2.2 _ (zeroLe _) _ _ hu hs).symm
  | lam a b hb =>
    change TmTySubN v (ctor2 _ _ 1) u (Aperture.PRA.lit e) at hs
    obtain ⟨x,y,cx,cy,eq,hx,hy⟩ := tmTySubLamView _ _ _ _ _ hu hs
    rw [eq,tyInstSub ρ hρ v hv a e _ cx hx,hb (d+1) e _ cy hy]
    rfl
  | app a b ha hb =>
    change TmTySubN v (appN _ _) u (Aperture.PRA.lit e) at hs
    obtain ⟨x,y,cx,cy,eq,hx,hy⟩ := tmTySubAppView _ _ _ _ _ hu hs
    rw [eq,ha _ _ _ cx hx,hb _ _ _ cy hy]
    rfl
  | gen k b hb =>
    change TmTySubN v (ctor2 _ _ 3) u (Aperture.PRA.lit e) at hs
    obtain ⟨w,cw,eq,hw⟩ := tmTySubGenView _ _ _ _ _ hu hs
    rw [eq,hb d (e+1) _ cw hw]
    rfl
  | spec f a hf =>
    change TmTySubN v (ctor2 _ _ 4) u (Aperture.PRA.lit e) at hs
    obtain ⟨x,y,cx,cy,eq,hx,hy⟩ := tmTySubSpecView _ _ _ _ _ hu hs
    rw [eq,hf _ _ _ cx hx,tyInstSub ρ hρ v hv a e _ cy hy]
    rfl
  | ask f hf =>
    change TmTySubN v (askN _) u (Aperture.PRA.lit e) at hs
    obtain ⟨w,cw,eq,hw⟩ := tmTySubAskView _ _ _ _ hu hs
    rw [eq,hf _ _ _ cw hw]
    rfl

#print axioms tmInstSub
#print axioms tmInstTySub
end
end NativeLongAsk.FinitePlan.Numeric
