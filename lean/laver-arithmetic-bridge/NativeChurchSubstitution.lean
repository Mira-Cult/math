import NativeCaptureAvoidance
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

theorem closedIterate (f a d e : Q B) (hf : TmClosed f d e) (ha : TmClosed a d e) (k : Q B) :
    TmClosed (iterateApp k f a) d e := by
  let P (k : Q B) := TmClosed (iterateApp k f a) d e
  have hp : Predicate B P := witnessTmClosed (root.next _)
    (termPRA3 iterateAppPR (Term.here B base) (Term.fixed (root.next _) f) (Term.fixed (root.next _) a))
    (Term.fixed (root.next _) d) (Term.fixed (root.next _) e)
  have h0 : P 0 := by
    change TmClosed (iterateApp (0:Q B) f a) d e
    rw [← praZero,iterateAppZero]; exact ha
  have hs (i : Q B) (hi : P i) : P (Numerics.S i) := by
    change TmClosed (iterateApp (Numerics.S i) f a) d e
    rw [← praSucc,iterateAppNext]
    exact closedTmApp _ _ _ _ hf hi
  exact inductionQ hp h0 hs k

theorem canonIterate (f a : Q B) (hf : Canon .term f) (ha : Canon .term a) (k : Q B) :
    Canon .term (iterateApp k f a) := by
  let P (k : Q B) := Canon .term (iterateApp k f a)
  have hp : Predicate B P := witnessCanon (root.next _) .term
    (termPRA3 iterateAppPR (Term.here B base) (Term.fixed (root.next _) f) (Term.fixed (root.next _) a))
  have h0 : P 0 := by
    change Canon .term (iterateApp (0:Q B) f a)
    rw [← praZero,iterateAppZero]; exact ha
  have hs (i : Q B) (hi : P i) : P (Numerics.S i) := by
    change Canon .term (iterateApp (Numerics.S i) f a)
    rw [← praSucc,iterateAppNext]
    exact canonTermApp _ _ hf hi
  exact inductionQ hp h0 hs k

theorem iterateBuildEq (k : Q B) :
    iterBuild k = iterateApp k (varN (Aperture.PRA.lit 1)) (varN Aperture.PRA.Z) := by
  let f : Q B := varN (Aperture.PRA.lit 1)
  let a : Q B := varN Aperture.PRA.Z
  let P (k : Q B) := iterBuild k = iterateApp k f a
  have hp : Predicate B P := same (termPRA1 iterBuildPR (Term.here B base))
    (termPRA3 iterateAppPR (Term.here B base) (Term.fixed (root.next _) f) (Term.fixed (root.next _) a))
  have h0 : P 0 := by
    change iterBuild (0:Q B) = iterateApp (0:Q B) f a
    rw [← praZero,iterateAppZero,iterBuildZero]
  have hs (i : Q B) (hi : P i) : P (Numerics.S i) := by
    change iterBuild (Numerics.S i) = iterateApp (Numerics.S i) f a
    change iterBuild i = iterateApp i f a at hi
    rw [← praSucc,iterBuildNext,iterateAppNext,hi]
  exact inductionQ hp h0 hs k

theorem closedIter (k e : Q B) : TmClosed (iterBuild k) (Aperture.PRA.lit 2) e := by
  rw [iterateBuildEq]
  have h1 : (Aperture.PRA.lit 1 : Q B) <ₚ Aperture.PRA.lit 2 :=
    Aperture.PRA.leR _
  have h0 : (Aperture.PRA.Z : Q B) <ₚ Aperture.PRA.lit 2 :=
    Aperture.PRA.leStep _
  exact closedIterate _ _ _ _ (closedTmVar _ _ _ h1) (closedTmVar _ _ _ h0) k

theorem litOneVarN : (Aperture.PRA.lit 1 : Q B) = varN Aperture.PRA.Z := by
  have h : var0Code = 1 := by decide
  rw [← h]; unfold var0Code
  rw [← modelForkLit]; unfold varN
  rw [show (dbl (Aperture.PRA.Z:Q B)) = Aperture.PRA.Z from by unfold dbl; rw [Aperture.PRA.addZ]]
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem lit275ArrowN : (Aperture.PRA.lit 275 : Q B) =
    ctor2 (Aperture.PRA.lit 1) (Aperture.PRA.lit 1) 1 := by
  have h : var0Code = 1 := by decide
  have h' : arrow0Code = 275 := by decide
  unfold ctor2 ctor1
  rw [modelAtomLit,modelForkLit,modelForkLit,← h]
  exact congrArg Aperture.PRA.lit h'.symm

theorem closedNum (k : Q B) : TmClosed (numN (iterBuild k)) Aperture.PRA.Z Aperture.PRA.Z := by
  have ht : TyClosed (Aperture.PRA.lit 1 : Q B) (Aperture.PRA.lit 1) := by
    exact Eq.mp (congrArg (fun x : Q B => TyClosed x (Aperture.PRA.lit 1)) litOneVarN.symm)
      (closedTyVar _ _ (Aperture.PRA.leR _))
  have ht' : TyClosed (Aperture.PRA.lit 275 : Q B) (Aperture.PRA.lit 1) := by
    rw [lit275ArrowN]
    exact closedTyBinary 1 (.inl rfl) _ _ _ ht ht
  exact closedTmGen _ _ _ _ (closedTmLam _ _ _ _ ht' (closedTmLam _ _ _ _ ht (closedIter k _)))

theorem witnessSubIterOne (f : Q B) :
    Predicate B (fun k => ∀ u, Canon .term u →
      TmSubN f (iterBuild k) u (Aperture.PRA.lit 1) Aperture.PRA.Z →
      u = iterateApp k f (varN Aperture.PRA.Z)) := by
  apply allQ
  apply Form.arr
  · exact witnessCanon ((root.next _).next _) .term (Term.here B _)
  · apply Form.arr
    · exact witnessTmSub ((root.next _).next _) (Term.fixed ((root.next _).next _) f)
        (termPRA1 iterBuildPR (Term.here B base).old) (Term.here B _)
        (Term.fixed ((root.next _).next _) (Aperture.PRA.lit 1)) (Term.fixed ((root.next _).next _) Aperture.PRA.Z)
    · exact same (Term.here B _) (termPRA3 iterateAppPR (Term.here B base).old
        (Term.fixed ((root.next _).next _) f) (Term.fixed ((root.next _).next _) (varN Aperture.PRA.Z)))

theorem subIterOneZero (f u : Q B) (hu : Canon .term u)
    (hs : TmSubN f (iterBuild (Aperture.PRA.Z : Q B)) u (Aperture.PRA.lit 1) Aperture.PRA.Z) :
    u = iterateApp Aperture.PRA.Z f (varN Aperture.PRA.Z) := by
  rw [iterBuildZero] at hs
  rw [iterateAppZero]
  exact tmSubVarBelow _ _ _ _ _ (Aperture.PRA.leR _) hu hs

theorem subIterOneSucc (f i u : Q B) (hf : TmClosed f Aperture.PRA.Z Aperture.PRA.Z)
    (ih : ∀ u, Canon .term u → TmSubN f (iterBuild i) u (Aperture.PRA.lit 1) Aperture.PRA.Z →
      u = iterateApp i f (varN Aperture.PRA.Z))
    (hu : Canon .term u)
    (hs : TmSubN f (iterBuild (Aperture.PRA.S i)) u (Aperture.PRA.lit 1) Aperture.PRA.Z) :
    u = iterateApp (Aperture.PRA.S i) f (varN Aperture.PRA.Z) := by
  rw [iterBuildNext] at hs
  obtain ⟨v,w,cv,cw,eq,hv,hw⟩ := tmSubAppView _ _ _ _ _ _ hu hs
  have h1 := closedSubVarHit _ _ _ _ hf cv hv
  have h2 := ih _ cw hw
  rw [iterateAppNext,eq,h1,h2]

theorem subIterOne (f k u : Q B) (hf : TmClosed f Aperture.PRA.Z Aperture.PRA.Z)
    (hu : Canon .term u)
    (hs : TmSubN f (iterBuild k) u (Aperture.PRA.lit 1) Aperture.PRA.Z) :
    u = iterateApp k f (varN Aperture.PRA.Z) := by
  have H := inductionQ (witnessSubIterOne f) (by rw [← praZero]; exact subIterOneZero f)
    (by intro i ih; rw [← praSucc]; exact fun u hu hs => subIterOneSucc f i u hf ih hu hs) k
  exact H u hu hs

theorem witnessSubIterZero (f a : Q B) :
    Predicate B (fun k => ∀ u, Canon .term u →
      TmSubN a (iterateApp k f (varN Aperture.PRA.Z)) u Aperture.PRA.Z Aperture.PRA.Z →
      u = iterateApp k f a) := by
  apply allQ
  apply Form.arr
  · exact witnessCanon ((root.next _).next _) .term (Term.here B _)
  · apply Form.arr
    · exact witnessTmSub ((root.next _).next _) (Term.fixed ((root.next _).next _) a)
        (termPRA3 iterateAppPR (Term.here B base).old (Term.fixed ((root.next _).next _) f)
          (Term.fixed ((root.next _).next _) (varN Aperture.PRA.Z))) (Term.here B _)
        (Term.fixed ((root.next _).next _) Aperture.PRA.Z) (Term.fixed ((root.next _).next _) Aperture.PRA.Z)
    · exact same (Term.here B _) (termPRA3 iterateAppPR (Term.here B base).old
        (Term.fixed ((root.next _).next _) f) (Term.fixed ((root.next _).next _) a))

theorem subIterZeroBase (f a u : Q B) (ha : Canon .term a) (hu : Canon .term u)
    (hs : TmSubN a (iterateApp (Aperture.PRA.Z : Q B) f (varN Aperture.PRA.Z)) u Aperture.PRA.Z Aperture.PRA.Z) :
    u = iterateApp Aperture.PRA.Z f a := by
  rw [iterateAppZero] at hs ⊢
  exact (tmShiftZero _ _ _ _ ha hu (tmSubVarHit _ _ _ _ hs)).symm

theorem subIterZeroSucc (f a i u : Q B) (hf : TmClosed f Aperture.PRA.Z Aperture.PRA.Z)
    (ih : ∀ u, Canon .term u → TmSubN a (iterateApp i f (varN Aperture.PRA.Z)) u Aperture.PRA.Z Aperture.PRA.Z →
      u = iterateApp i f a)
    (hu : Canon .term u)
    (hs : TmSubN a (iterateApp (Aperture.PRA.S i) f (varN Aperture.PRA.Z)) u Aperture.PRA.Z Aperture.PRA.Z) :
    u = iterateApp (Aperture.PRA.S i) f a := by
  rw [iterateAppNext] at hs
  obtain ⟨v,w,cv,cw,eq,hv,hw⟩ := tmSubAppView _ _ _ _ _ _ hu hs
  have h1 := (hf.2.1 _ (leReflexive _) _ _ _ cv hv).symm
  have h2 := ih _ cw hw
  rw [iterateAppNext,eq,h1,h2]

theorem subIterZero (f a k u : Q B) (hf : TmClosed f Aperture.PRA.Z Aperture.PRA.Z)
    (ha : Canon .term a) (hu : Canon .term u)
    (hs : TmSubN a (iterateApp k f (varN Aperture.PRA.Z)) u Aperture.PRA.Z Aperture.PRA.Z) :
    u = iterateApp k f a := by
  have H := inductionQ (witnessSubIterZero f a) (by rw [← praZero]; exact fun u hu hs => subIterZeroBase f a u ha hu hs)
    (by intro i ih; rw [← praSucc]; exact fun u hu hs => subIterZeroSucc f a i u hf ih hu hs) k
  exact H u hu hs

theorem witnessTySubIter (s d : Q B) :
    Predicate B (fun k => ∀ u, Canon .term u →
      TmTySubN s (iterBuild k) u d → u = iterBuild k) := by
  apply allQ
  apply Form.arr
  · exact witnessCanon ((root.next _).next _) .term (Term.here B _)
  · apply Form.arr
    · exact witnessTmTySub ((root.next _).next _) (Term.fixed ((root.next _).next _) s)
        (termPRA1 iterBuildPR (Term.here B base).old) (Term.here B _) (Term.fixed ((root.next _).next _) d)
    · exact same (Term.here B _) (termPRA1 iterBuildPR (Term.here B base).old)

theorem tySubIterZero (s d u : Q B) (hu : Canon .term u)
    (hs : TmTySubN s (iterBuild (Aperture.PRA.Z : Q B)) u d) : u = iterBuild (Aperture.PRA.Z : Q B) := by
  rw [iterBuildZero] at hs ⊢
  exact tmTySubVarFixed _ _ _ _ hu hs

theorem tySubIterSucc (s d i u : Q B) (ih : ∀ u, Canon .term u → TmTySubN s (iterBuild i) u d → u = iterBuild i)
    (hu : Canon .term u) (hs : TmTySubN s (iterBuild (Aperture.PRA.S i)) u d) : u = iterBuild (Aperture.PRA.S i) := by
  rw [iterBuildNext] at hs ⊢
  obtain ⟨v,w,cv,cw,eq,hv,hw⟩ := tmTySubAppView _ _ _ _ _ hu hs
  rw [eq,tmTySubVarFixed _ _ _ _ cv hv,ih _ cw hw]

theorem tySubIterFixed (s d k u : Q B) (hu : Canon .term u)
    (hs : TmTySubN s (iterBuild k) u d) : u = iterBuild k := by
  have H := inductionQ (witnessTySubIter s d) (by rw [← praZero]; exact tySubIterZero s d)
    (by intro i ih; rw [← praSucc]; exact fun u hu hs => tySubIterSucc s d i u ih hu hs) k
  exact H u hu hs

#print axioms closedNum
#print axioms subIterOne
#print axioms subIterZero
#print axioms tySubIterFixed
end
end NativeLongAsk.FinitePlan.Numeric
