import NativeInstantiatedSyntax
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

theorem tySubVarBelow (s i d u : Q B) (hl : i <ₚ d) (hu : Canon .ty u)
    (hs : TySubN s (varN i) u d) : u = varN i := by
  rcases tySubView _ _ _ _ hs with ⟨_,_,ht,hi⟩|⟨_,hi,_⟩|⟨_,hi,_,_⟩|⟨k,hk,ht,_,_,_⟩|⟨k,hk,ht,_,_,_⟩
  · rw [varIndex] at hi
    rw [canonTyVarFields u hu ht,hi]
  · rw [varIndex] at hi
    exact False.elim (Aperture.PRA.ltNe hl hi)
  · rw [varIndex] at hi
    exact False.elim (Aperture.PRA.notLT _ (Aperture.PRA.leTrans hi (Aperture.PRA.leTrans (Aperture.PRA.leStep i) hl)))
  all_goals rw [varTag] at ht
  all_goals have eq := litInj (a:=0) ht
  all_goals omega

theorem closedTySubVarHit (s d u : Q B) (hc : TyClosed s Aperture.PRA.Z)
    (hu : Canon .ty u) (hs : TySubN s (varN d) u d) : u = s :=
  ((hc _ (leReflexive _)).1 _ _ hu (tySubVarHit _ _ _ hs)).symm

theorem tySubBinaryView (k : Nat) (hk : k=1 ∨ k=4) (s a b u d : Q B) (hu : Canon .ty u)
    (hs : TySubN s (ctor2 a b k) u d) :
    ∃ v w, Canon .ty v ∧ Canon .ty w ∧ u = ctor2 v w k ∧ TySubN s a v d ∧ TySubN s b w d := by
  rcases tySubView _ _ _ _ hs with ⟨ht,_,_,_⟩|⟨ht,_,_⟩|⟨ht,_,_,_⟩|⟨j,hj,ht,ht',h1,h2⟩|⟨j,hj,ht,_,_,_⟩
  all_goals rw [ctor2Tag] at ht
  all_goals have eq := litInj ht
  all_goals try omega
  subst j
  obtain ⟨cv,cw,eq⟩ := canonTyBinaryFields u hu _ ht' hk
  rw [ctor2Left] at h1
  rw [ctor2Right] at h2
  exact ⟨_,_,cv,cw,eq,h1,h2⟩

theorem tySubBinderView (k : Nat) (hk : k=2 ∨ k=3) (s a b u d : Q B) (hu : Canon .ty u)
    (hs : TySubN s (ctor2 a b k) u d) :
    ∃ w, Canon .ty w ∧ u = ctor2 a w k ∧ TySubN s b w (Aperture.PRA.S d) := by
  rcases tySubView _ _ _ _ hs with ⟨ht,_,_,_⟩|⟨ht,_,_⟩|⟨ht,_,_,_⟩|⟨j,hj,ht,_,_,_⟩|⟨j,hj,ht,ht',h1,h2⟩
  all_goals rw [ctor2Tag] at ht
  all_goals have eq := litInj ht
  all_goals try omega
  subst j
  obtain ⟨_,cw,eu⟩ := canonTyBinderFields u hu _ ht' hk
  rw [ctor2Left] at h1
  rw [ctor2Right] at h2
  exact ⟨_,cw,eu.trans (by rw [h1]),h2⟩

theorem tyInstSub (ρ : Nat → Q B) (hρ : TyEnv ρ) (v : Q B)
    (hv : TyClosed v Aperture.PRA.Z) (t : Ty) (d : Nat) (u : Q B) (hu : Canon .ty u)
    (hs : TySubN v (tyInst ρ (d+1) t) u (Aperture.PRA.lit d)) :
    u = tyInst (extendEnv v ρ) d t := by
  induction t generalizing d u with
  | var i =>
    simp only [tyInst] at hs ⊢
    by_cases h : i<d
    · rw [ite_eq_left h,show (if i<d+1 then varN (Aperture.PRA.lit i) else ρ (i-(d+1))) = varN (Aperture.PRA.lit i) from ite_eq_left (by omega)] at *
      exact tySubVarBelow _ _ _ _ (litModelLt i d h) hu hs
    · rw [ite_eq_right h]
      by_cases eq : i=d
      · subst i
        rw [ite_eq_left (by omega : d<d+1)] at hs
        rw [Nat.sub_self]
        exact closedTySubVarHit _ _ _ hv hu hs
      · have h' : ¬ i<d+1 := by omega
        rw [ite_eq_right h'] at hs
        have hdiff : i-d = (i-(d+1))+1 := by omega
        rw [hdiff]
        exact (((hρ _).2 _ (zeroLe _)).2 _ _ hu hs).symm
  | arr a b ha hb =>
    change TySubN v (ctor2 _ _ 1) u (Aperture.PRA.lit d) at hs
    obtain ⟨x,y,cx,cy,eq,hx,hy⟩ := tySubBinaryView 1 (.inl rfl) _ _ _ _ _ hu hs
    rw [eq,ha _ _ cx hx,hb _ _ cy hy]
    rfl
  | all k b hb =>
    change TySubN v (ctor2 _ _ 2) u (Aperture.PRA.lit d) at hs
    obtain ⟨x,cx,eq,hx⟩ := tySubBinderView 2 (.inl rfl) _ _ _ _ _ hu hs
    rw [eq,hb (d+1) _ cx hx]
    rfl
  | lam k b hb =>
    change TySubN v (ctor2 _ _ 3) u (Aperture.PRA.lit d) at hs
    obtain ⟨x,cx,eq,hx⟩ := tySubBinderView 3 (.inr rfl) _ _ _ _ _ hu hs
    rw [eq,hb (d+1) _ cx hx]
    rfl
  | app a b ha hb =>
    change TySubN v (ctor2 _ _ 4) u (Aperture.PRA.lit d) at hs
    obtain ⟨x,y,cx,cy,eq,hx,hy⟩ := tySubBinaryView 4 (.inr rfl) _ _ _ _ _ hu hs
    rw [eq,ha _ _ cx hx,hb _ _ cy hy]
    rfl

#print axioms tyInstSub
end
end NativeLongAsk.FinitePlan.Numeric
