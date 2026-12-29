import NativeClosedCandidate
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

theorem tmSubVarBelow (s i d e u : Q B) (hl : i <ₚ d) (hu : Canon .term u)
    (hs : TmSubN s (varN i) u d e) : u = varN i := by
  rcases tmSubView _ _ _ _ _ hs with ⟨_,_,ht,hi⟩|⟨_,hi,_⟩|⟨_,hi,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_⟩
  · rw [varIndex] at hi
    rw [canonVarFields u hu ht,hi]
  · rw [varIndex] at hi
    exact False.elim (Aperture.PRA.ltNe hl hi)
  · rw [varIndex] at hi
    exact False.elim (Aperture.PRA.notLT _ (Aperture.PRA.leTrans hi (Aperture.PRA.leTrans (Aperture.PRA.leStep i) hl)))
  all_goals rw [varTag] at ht
  all_goals have eq := litInj (a:=0) ht
  all_goals omega

theorem tmSubVarHit (s d e u : Q B) (hs : TmSubN s (varN d) u d e) :
    TmShiftN s u Aperture.PRA.Z d Aperture.PRA.Z e := by
  rcases tmSubView _ _ _ _ _ hs with ⟨_,hi,_,_⟩|⟨_,_,h⟩|⟨_,hi,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_⟩
  · rw [varIndex] at hi; exact False.elim (Aperture.PRA.notLT _ hi)
  · exact h
  · rw [varIndex] at hi; exact False.elim (Aperture.PRA.notLT _ hi)
  all_goals rw [varTag] at ht
  all_goals have eq := litInj (a:=0) ht
  all_goals omega

theorem closedSubVarHit (s d e u : Q B) (hc : TmClosed s Aperture.PRA.Z Aperture.PRA.Z)
    (hu : Canon .term u) (hs : TmSubN s (varN d) u d e) : u = s :=
  (hc.1 _ _ (leReflexive _) (leReflexive _) _ _ _ hu (tmSubVarHit _ _ _ _ hs)).symm

theorem tmSubAppView (s f a u d e : Q B) (hu : Canon .term u)
    (hs : TmSubN s (appN f a) u d e) :
    ∃ v w, Canon .term v ∧ Canon .term w ∧ u = appN v w ∧
      TmSubN s f v d e ∧ TmSubN s a w d e := by
  rcases tmSubView _ _ _ _ _ hs with ⟨ht,_,_,_⟩|⟨ht,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,ht',h1,h2⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_⟩
  all_goals rw [(appShape f a).1] at ht
  all_goals have eq := litInj (a:=2) ht
  all_goals try omega
  obtain ⟨cv,cw,eq⟩ := canonAppFields u hu ht'
  rw [(appShape f a).2.1] at h1
  rw [(appShape f a).2.2] at h2
  exact ⟨_,_,cv,cw,eq,h1,h2⟩

theorem tmTySubAppView (s f a u d : Q B) (hu : Canon .term u)
    (hs : TmTySubN s (appN f a) u d) :
    ∃ v w, Canon .term v ∧ Canon .term w ∧ u = appN v w ∧
      TmTySubN s f v d ∧ TmTySubN s a w d := by
  rcases tmTySubView _ _ _ _ hs with ⟨ht,_,_⟩|⟨ht,_,_,_⟩|⟨ht,ht',h1,h2⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_⟩
  all_goals rw [(appShape f a).1] at ht
  all_goals have eq := litInj (a:=2) ht
  all_goals try omega
  obtain ⟨cv,cw,eq⟩ := canonAppFields u hu ht'
  rw [(appShape f a).2.1] at h1
  rw [(appShape f a).2.2] at h2
  exact ⟨_,_,cv,cw,eq,h1,h2⟩

theorem tmTySubVarFixed (s i u d : Q B) (hu : Canon .term u)
    (hs : TmTySubN s (varN i) u d) : u = varN i := by
  rcases tmTySubView _ _ _ _ hs with ⟨_,ht,h⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_⟩
  · rw [canonVarFields u hu ht,← h,varIndex]
  all_goals rw [varTag] at ht
  all_goals have eq := litInj (a:=0) ht
  all_goals omega

theorem tmSubLamView (s a b u d e : Q B) (hu : Canon .term u)
    (hs : TmSubN s (ctor2 a b 1) u d e) :
    ∃ w, Canon .term w ∧ u = ctor2 a w 1 ∧ TmSubN s b w (Aperture.PRA.S d) e := by
  rcases tmSubView _ _ _ _ _ hs with ⟨ht,_,_,_⟩|⟨ht,_,_⟩|⟨ht,_,_,_⟩|⟨ht,ht',h1,h2⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_⟩
  all_goals rw [ctor2Tag] at ht
  all_goals have eq := litInj (a:=1) ht
  all_goals try omega
  obtain ⟨_,cw,eq⟩ := canonLamFields u hu ht'
  rw [ctor2Left] at h1
  rw [ctor2Right] at h2
  exact ⟨_,cw,eq.trans (by rw [h1]),h2⟩

theorem tmTySubLamView (s a b u d : Q B) (hu : Canon .term u)
    (hs : TmTySubN s (ctor2 a b 1) u d) :
    ∃ v w, Canon .ty v ∧ Canon .term w ∧ u = ctor2 v w 1 ∧ TySubN s a v d ∧ TmTySubN s b w d := by
  rcases tmTySubView _ _ _ _ hs with ⟨ht,_,_⟩|⟨ht,ht',h1,h2⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_⟩
  all_goals rw [ctor2Tag] at ht
  all_goals have eq := litInj (a:=1) ht
  all_goals try omega
  obtain ⟨cv,cw,eq⟩ := canonLamFields u hu ht'
  rw [ctor2Left] at h1
  rw [ctor2Right] at h2
  exact ⟨_,_,cv,cw,eq,h1,h2⟩

theorem tySubVarHit (s d u : Q B) (hs : TySubN s (varN d) u d) :
    TyShiftN s u Aperture.PRA.Z d := by
  rcases tySubView _ _ _ _ hs with ⟨_,hi,_,_⟩|⟨_,_,h⟩|⟨_,hi,_,_⟩|⟨k,hk,ht,_,_,_⟩|⟨k,hk,ht,_,_,_⟩
  · rw [varIndex] at hi; exact False.elim (Aperture.PRA.notLT _ hi)
  · exact h
  · rw [varIndex] at hi; exact False.elim (Aperture.PRA.notLT _ hi)
  all_goals rw [varTag] at ht
  all_goals have eq := litInj (a:=0) ht
  all_goals omega

theorem tySubZeroVar (s u : Q B) (hs : Canon .ty s) (hu : Canon .ty u)
    (h : TySubN s (varN Aperture.PRA.Z) u Aperture.PRA.Z) : u=s :=
  (tyShiftZero _ _ _ hs hu (tySubVarHit _ _ _ h)).symm

theorem tySubArrowView (s a b u d : Q B) (hu : Canon .ty u)
    (hs : TySubN s (ctor2 a b 1) u d) :
    ∃ v w, Canon .ty v ∧ Canon .ty w ∧ u = ctor2 v w 1 ∧ TySubN s a v d ∧ TySubN s b w d := by
  rcases tySubView _ _ _ _ hs with ⟨ht,_,_,_⟩|⟨ht,_,_⟩|⟨ht,_,_,_⟩|⟨k,hk,ht,ht',h1,h2⟩|⟨k,hk,ht,_,_,_⟩
  all_goals rw [ctor2Tag] at ht
  all_goals have eq := litInj (a:=1) ht
  all_goals try omega
  subst k
  obtain ⟨cv,cw,eq⟩ := canonTyBinaryFields u hu _ ht' (.inl rfl)
  rw [ctor2Left] at h1
  rw [ctor2Right] at h2
  exact ⟨_,_,cv,cw,eq,h1,h2⟩

#print axioms closedSubVarHit
#print axioms tmSubAppView
#print axioms tmTySubLamView
end
end NativeLongAsk.FinitePlan.Numeric
