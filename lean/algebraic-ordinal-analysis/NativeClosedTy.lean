import NativeClosedSyntax
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}
private theorem congrTwo {A C D : Type} {a b : A} {c d : C} (f : A → C → D) (h : a=b) (h' : c=d) : f a c = f b d := by rw [h,h']

theorem closedTyVar (i e : Q B) (h : i <ₚ e) : TyClosed (varN i) e := by
  intro d hd
  have hl := ltOfLtLe h hd
  refine ⟨?_,?_⟩
  · intro δ u hu hs
    rcases tyShiftView _ _ _ _ hs with ⟨_,ht,hi⟩|⟨k,hk,ht,_,_,_⟩|⟨k,hk,ht,_,_,_⟩
    · rw [varIndex,shiftedIndex,Aperture.PRA.Exec.small hl] at hi
      rw [canonTyVarFields u hu ht,hi]
    all_goals rw [varTag] at ht
    all_goals have eq := litInj (a:=0) ht
    all_goals omega
  · intro s u hu hs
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

theorem closedTyBinary (k : Nat) (hk : k=1 ∨ k=4) (x y e : Q B)
    (hx : TyClosed x e) (hy : TyClosed y e) : TyClosed (ctor2 x y k) e := by
  intro d hd
  refine ⟨?_,?_⟩
  · intro δ u hu hs
    rcases tyShiftView _ _ _ _ hs with ⟨ht,_,_⟩|⟨j,hj,ht,ht',h1,h2⟩|⟨j,hj,ht,_,_,_⟩
    · rw [ctor2Tag] at ht
      have eq := litInj ht; omega
    · rw [ctor2Tag] at ht
      have eq := litInj ht; subst j
      obtain ⟨ha,hb,eq⟩ := canonTyBinaryFields u hu _ ht' hk
      rw [ctor2Left] at h1
      rw [ctor2Right] at h2
      exact (congrTwo (fun a b => ctor2 a b k) ((hx _ hd).1 _ _ ha h1) ((hy _ hd).1 _ _ hb h2)).trans eq.symm
    · rw [ctor2Tag] at ht
      have eq := litInj ht; omega
  · intro s u hu hs
    rcases tySubView _ _ _ _ hs with ⟨ht,_,_,_⟩|⟨ht,_,_⟩|⟨ht,_,_,_⟩|⟨j,hj,ht,ht',h1,h2⟩|⟨j,hj,ht,_,_,_⟩
    all_goals rw [ctor2Tag] at ht
    all_goals have eq := litInj ht
    all_goals try omega
    subst j
    obtain ⟨ha,hb,eq⟩ := canonTyBinaryFields u hu _ ht' hk
    rw [ctor2Left] at h1
    rw [ctor2Right] at h2
    exact (congrTwo (fun a b => ctor2 a b k) ((hx _ hd).2 _ _ ha h1) ((hy _ hd).2 _ _ hb h2)).trans eq.symm

theorem closedTyBinder (k : Nat) (hk : k=2 ∨ k=3) (x y e : Q B)
    (hy : TyClosed y (Aperture.PRA.S e)) : TyClosed (ctor2 x y k) e := by
  intro d hd
  have hd' := succLe hd
  refine ⟨?_,?_⟩
  · intro δ u hu hs
    rcases tyShiftView _ _ _ _ hs with ⟨ht,_,_⟩|⟨j,hj,ht,_,_,_⟩|⟨j,hj,ht,ht',h1,h2⟩
    all_goals rw [ctor2Tag] at ht
    all_goals have eq := litInj ht
    all_goals try omega
    subst j
    obtain ⟨_,hb,eq⟩ := canonTyBinderFields u hu _ ht' hk
    rw [ctor2Left] at h1
    rw [ctor2Right] at h2
    exact (congrTwo (fun a b => ctor2 a b k) h1 ((hy _ hd').1 _ _ hb h2)).trans eq.symm
  · intro s u hu hs
    rcases tySubView _ _ _ _ hs with ⟨ht,_,_,_⟩|⟨ht,_,_⟩|⟨ht,_,_,_⟩|⟨j,hj,ht,_,_,_⟩|⟨j,hj,ht,ht',h1,h2⟩
    all_goals rw [ctor2Tag] at ht
    all_goals have eq := litInj ht
    all_goals try omega
    subst j
    obtain ⟨_,hb,eq⟩ := canonTyBinderFields u hu _ ht' hk
    rw [ctor2Left] at h1
    rw [ctor2Right] at h2
    exact (congrTwo (fun a b => ctor2 a b k) h1 ((hy _ hd').2 _ _ hb h2)).trans eq.symm

#print axioms closedTyVar
#print axioms closedTyBinary
#print axioms closedTyBinder
end
end NativeLongAsk.FinitePlan.Numeric
