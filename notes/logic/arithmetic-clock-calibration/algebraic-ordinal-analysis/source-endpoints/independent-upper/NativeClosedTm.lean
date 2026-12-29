import NativeClosedTy
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

private theorem congrTwo {A C D : Type} {a b : A} {c d : C} (f : A → C → D) (h : a=b) (h' : c=d) : f a c = f b d := by rw [h,h']

theorem closedTmVar (i d e : Q B) (h : i <ₚ d) : TmClosed (varN i) d e := by
  refine ⟨?_,?_,?_⟩
  · intro d' e' hd _ δ ε u hu hs
    have hl := ltOfLtLe h hd
    rcases tmShiftView _ _ _ _ _ _ hs with ⟨_,ht,hi⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_⟩
    · rw [varIndex,shiftedIndex,Aperture.PRA.Exec.small hl] at hi
      rw [canonVarFields u hu ht,hi]
    all_goals rw [varTag] at ht
    all_goals have eq := litInj (a:=0) ht
    all_goals omega
  · intro d' hd s e' u hu hs
    have hl := ltOfLtLe h hd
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
  · intro e' he s u hu hs
    rcases tmTySubView _ _ _ _ hs with ⟨_,ht,hi⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_⟩
    · rw [canonVarFields u hu ht,← hi,varIndex]
    all_goals rw [varTag] at ht
    all_goals have eq := litInj (a:=0) ht
    all_goals omega

theorem closedTmLam (x y d e : Q B) (hx : TyClosed x e) (hy : TmClosed y (Aperture.PRA.S d) e) : TmClosed (ctor2 x y 1) d e := by
  refine ⟨?_,?_,?_⟩
  · intro d' e' hd he δ ε u hu hs
    rcases tmShiftView _ _ _ _ _ _ hs with ⟨ht,_,_⟩|⟨ht,ht',h1,h2⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_⟩
    all_goals rw [ctor2Tag] at ht
    all_goals have eq := litInj ht
    all_goals try omega
    obtain ⟨ha,hb,eq⟩ := canonLamFields u hu ht'
    rw [ctor2Left] at h1
    rw [ctor2Right] at h2
    exact (congrTwo (fun a b => ctor2 a b 1) ((hx _ he).1 _ _ ha h1) (hy.1 _ _ (succLe hd) he _ _ _ hb h2)).trans eq.symm
  · intro d' hd s e' u hu hs
    rcases tmSubView _ _ _ _ _ hs with ⟨ht,_,_,_⟩|⟨ht,_,_⟩|⟨ht,_,_,_⟩|⟨ht,ht',h1,h2⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_⟩
    all_goals rw [ctor2Tag] at ht
    all_goals have eq := litInj ht
    all_goals try omega
    obtain ⟨_,hb,eq⟩ := canonLamFields u hu ht'
    rw [ctor2Left] at h1
    rw [ctor2Right] at h2
    exact (congrTwo (fun a b => ctor2 a b 1) h1 (hy.2.1 _ (succLe hd) _ _ _ hb h2)).trans eq.symm
  · intro e' he s u hu hs
    rcases tmTySubView _ _ _ _ hs with ⟨ht,_,_⟩|⟨ht,ht',h1,h2⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_⟩
    all_goals rw [ctor2Tag] at ht
    all_goals have eq := litInj ht
    all_goals try omega
    obtain ⟨ha,hb,eq⟩ := canonLamFields u hu ht'
    rw [ctor2Left] at h1
    rw [ctor2Right] at h2
    exact (congrTwo (fun a b => ctor2 a b 1) ((hx _ he).2 _ _ ha h1) (hy.2.2 _ he _ _ hb h2)).trans eq.symm

theorem closedTmApp (x y d e : Q B) (hx : TmClosed x d e) (hy : TmClosed y d e) : TmClosed (ctor2 x y 2) d e := by
  refine ⟨?_,?_,?_⟩
  · intro d' e' hd he δ ε u hu hs
    rcases tmShiftView _ _ _ _ _ _ hs with ⟨ht,_,_⟩|⟨ht,_,_,_⟩|⟨ht,ht',h1,h2⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_⟩
    all_goals rw [ctor2Tag] at ht
    all_goals have eq := litInj ht
    all_goals try omega
    obtain ⟨ha,hb,eq⟩ := canonAppFields u hu ht'
    rw [ctor2Left] at h1
    rw [ctor2Right] at h2
    exact (congrTwo (fun a b => ctor2 a b 2) (hx.1 _ _ hd he _ _ _ ha h1) (hy.1 _ _ hd he _ _ _ hb h2)).trans eq.symm
  · intro d' hd s e' u hu hs
    rcases tmSubView _ _ _ _ _ hs with ⟨ht,_,_,_⟩|⟨ht,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,ht',h1,h2⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_⟩
    all_goals rw [ctor2Tag] at ht
    all_goals have eq := litInj ht
    all_goals try omega
    obtain ⟨ha,hb,eq⟩ := canonAppFields u hu ht'
    rw [ctor2Left] at h1
    rw [ctor2Right] at h2
    exact (congrTwo (fun a b => ctor2 a b 2) (hx.2.1 _ hd _ _ _ ha h1) (hy.2.1 _ hd _ _ _ hb h2)).trans eq.symm
  · intro e' he s u hu hs
    rcases tmTySubView _ _ _ _ hs with ⟨ht,_,_⟩|⟨ht,_,_,_⟩|⟨ht,ht',h1,h2⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_⟩
    all_goals rw [ctor2Tag] at ht
    all_goals have eq := litInj ht
    all_goals try omega
    obtain ⟨ha,hb,eq⟩ := canonAppFields u hu ht'
    rw [ctor2Left] at h1
    rw [ctor2Right] at h2
    exact (congrTwo (fun a b => ctor2 a b 2) (hx.2.2 _ he _ _ ha h1) (hy.2.2 _ he _ _ hb h2)).trans eq.symm

theorem closedTmGen (x y d e : Q B) (hy : TmClosed y d (Aperture.PRA.S e)) : TmClosed (ctor2 x y 3) d e := by
  refine ⟨?_,?_,?_⟩
  · intro d' e' hd he δ ε u hu hs
    rcases tmShiftView _ _ _ _ _ _ hs with ⟨ht,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,ht',h1,h2⟩|⟨ht,_,_,_⟩|⟨ht,_,_⟩
    all_goals rw [ctor2Tag] at ht
    all_goals have eq := litInj ht
    all_goals try omega
    obtain ⟨_,hb,eq⟩ := canonGenFields u hu ht'
    rw [ctor2Left] at h1
    rw [ctor2Right] at h2
    exact (congrTwo (fun a b => ctor2 a b 3) h1 (hy.1 _ _ hd (succLe he) _ _ _ hb h2)).trans eq.symm
  · intro d' hd s e' u hu hs
    rcases tmSubView _ _ _ _ _ hs with ⟨ht,_,_,_⟩|⟨ht,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,ht',h1,h2⟩|⟨ht,_,_,_⟩|⟨ht,_,_⟩
    all_goals rw [ctor2Tag] at ht
    all_goals have eq := litInj ht
    all_goals try omega
    obtain ⟨_,hb,eq⟩ := canonGenFields u hu ht'
    rw [ctor2Left] at h1
    rw [ctor2Right] at h2
    exact (congrTwo (fun a b => ctor2 a b 3) h1 (hy.2.1 _ hd _ _ _ hb h2)).trans eq.symm
  · intro e' he s u hu hs
    rcases tmTySubView _ _ _ _ hs with ⟨ht,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,ht',h1,h2⟩|⟨ht,_,_,_⟩|⟨ht,_,_⟩
    all_goals rw [ctor2Tag] at ht
    all_goals have eq := litInj ht
    all_goals try omega
    obtain ⟨_,hb,eq⟩ := canonGenFields u hu ht'
    rw [ctor2Left] at h1
    rw [ctor2Right] at h2
    exact (congrTwo (fun a b => ctor2 a b 3) h1 (hy.2.2 _ (succLe he) _ _ hb h2)).trans eq.symm

theorem closedTmSpec (x y d e : Q B) (hx : TmClosed x d e) (hy : TyClosed y e) : TmClosed (ctor2 x y 4) d e := by
  refine ⟨?_,?_,?_⟩
  · intro d' e' hd he δ ε u hu hs
    rcases tmShiftView _ _ _ _ _ _ hs with ⟨ht,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,ht',h1,h2⟩|⟨ht,_,_⟩
    all_goals rw [ctor2Tag] at ht
    all_goals have eq := litInj ht
    all_goals try omega
    obtain ⟨ha,hb,eq⟩ := canonSpecFields u hu ht'
    rw [ctor2Left] at h1
    rw [ctor2Right] at h2
    exact (congrTwo (fun a b => ctor2 a b 4) (hx.1 _ _ hd he _ _ _ ha h1) ((hy _ he).1 _ _ hb h2)).trans eq.symm
  · intro d' hd s e' u hu hs
    rcases tmSubView _ _ _ _ _ hs with ⟨ht,_,_,_⟩|⟨ht,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,ht',h1,h2⟩|⟨ht,_,_⟩
    all_goals rw [ctor2Tag] at ht
    all_goals have eq := litInj ht
    all_goals try omega
    obtain ⟨ha,_,eq⟩ := canonSpecFields u hu ht'
    rw [ctor2Right] at h1
    rw [ctor2Left] at h2
    exact (congrTwo (fun a b => ctor2 a b 4) (hx.2.1 _ hd _ _ _ ha h2) h1).trans eq.symm
  · intro e' he s u hu hs
    rcases tmTySubView _ _ _ _ hs with ⟨ht,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,ht',h1,h2⟩|⟨ht,_,_⟩
    all_goals rw [ctor2Tag] at ht
    all_goals have eq := litInj ht
    all_goals try omega
    obtain ⟨ha,hb,eq⟩ := canonSpecFields u hu ht'
    rw [ctor2Left] at h1
    rw [ctor2Right] at h2
    exact (congrTwo (fun a b => ctor2 a b 4) (hx.2.2 _ he _ _ ha h1) ((hy _ he).2 _ _ hb h2)).trans eq.symm

theorem closedTmAsk (x d e : Q B) (hx : TmClosed x d e) : TmClosed (askN x) d e := by
  refine ⟨?_,?_,?_⟩
  · intro d' e' hd he δ ε u hu hs
    rcases tmShiftView _ _ _ _ _ _ hs with ⟨ht,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,ht',h1⟩
    all_goals rw [(askShape x).1] at ht
    all_goals have eq := litInj ht
    all_goals try omega
    obtain ⟨ha,eq⟩ := canonAskFields u hu ht'
    rw [(askShape x).2] at h1
    exact (congrArg askN (hx.1 _ _ hd he _ _ _ ha h1)).trans eq.symm
  · intro d' hd s e' u hu hs
    rcases tmSubView _ _ _ _ _ hs with ⟨ht,_,_,_⟩|⟨ht,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,ht',h1⟩
    all_goals rw [(askShape x).1] at ht
    all_goals have eq := litInj ht
    all_goals try omega
    obtain ⟨ha,eq⟩ := canonAskFields u hu ht'
    rw [(askShape x).2] at h1
    exact (congrArg askN (hx.2.1 _ hd _ _ _ ha h1)).trans eq.symm
  · intro e' he s u hu hs
    rcases tmTySubView _ _ _ _ hs with ⟨ht,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,_,_,_⟩|⟨ht,ht',h1⟩
    all_goals rw [(askShape x).1] at ht
    all_goals have eq := litInj ht
    all_goals try omega
    obtain ⟨ha,eq⟩ := canonAskFields u hu ht'
    rw [(askShape x).2] at h1
    exact (congrArg askN (hx.2.2 _ he _ _ ha h1)).trans eq.symm

#print axioms closedTmVar
#print axioms closedTmLam
#print axioms closedTmApp
#print axioms closedTmGen
#print axioms closedTmSpec
#print axioms closedTmAsk
end
end NativeLongAsk.FinitePlan.Numeric
