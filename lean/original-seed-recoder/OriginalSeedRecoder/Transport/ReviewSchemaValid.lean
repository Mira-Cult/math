import OriginalSeedRecoder.Transport.ReviewSub

/-! The object formulas generated for comprehension, extensionality and
    induction are well scoped at the advertised grade. This checks their
    actual numerical encodings, including the two variables in extensionality. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk
open Exec (ltLit)

theorem formImp {c a b : M} (ha : wfM c a ≠ Z) (hb : wfM c b ≠ Z) :
    wfM c (bin 4 a b) ≠ Z :=
  (wfBinary (ltLit (show 3 < 4 by decide)) (ltLit (show 4 < 7 by decide)) c a b).mpr ⟨ha,hb⟩
theorem formAnd {c a b : M} (ha : wfM c a ≠ Z) (hb : wfM c b ≠ Z) :
    wfM c (bin 5 a b) ≠ Z :=
  (wfBinary (ltLit (show 3 < 5 by decide)) (ltLit (show 5 < 7 by decide)) c a b).mpr ⟨ha,hb⟩
theorem formOr {c a b : M} (ha : wfM c a ≠ Z) (hb : wfM c b ≠ Z) :
    wfM c (bin 6 a b) ≠ Z :=
  (wfBinary (ltLit (show 3 < 6 by decide)) (ltLit (show 6 < 7 by decide)) c a b).mpr ⟨ha,hb⟩
theorem formIff {c a b : M} (ha : wfM c a ≠ Z) (hb : wfM c b ≠ Z) :
    wfM c (bic a b) ≠ Z := formAnd (formImp ha hb) (formImp hb ha)

theorem formAll {c s a : M} (g : s <ₚ F c) (ha : wfM (pushM c s) a ≠ Z) :
    wfM c (bin 7 s a) ≠ Z := (wfQuant (leR _) c s a).mpr ⟨g,ha⟩
theorem formEx {c s a : M} (g : s <ₚ F c) (ha : wfM (pushM c s) a ≠ Z) :
    wfM c (bin 8 s a) ≠ Z :=
  (wfQuant (leLiteral (show 7 ≤ 8 by decide)) c s a).mpr ⟨g,ha⟩
theorem formEq {c s a b : M} (g : s <ₚ F c) (ha : hasM c s a ≠ Z) (hb : hasM c s b ≠ Z) :
    wfM c (equality s a b) ≠ Z := (wfEq ..).mpr ⟨⟨g,ha⟩,hb⟩

theorem var0Has {c s : M} (g : s <ₚ F c) (a : Z <ₚ depth c s) :
    hasM c s (pairN s Z) ≠ Z := by
  rcases peel s with rfl|⟨t,rfl⟩
  · rw [hasNum]
    have e := (wfVar c Z).mpr ⟨g,a⟩
    rw [zeroPair] at e;exact ⟨e,rfl⟩
  · rw [hasSet];exact ⟨⟨g,a⟩,rfl⟩

theorem lowerValid {c s : M} (g : S s <ₚ F c) : s <ₚ F c :=
  leTrans (leStep _) g

theorem formMember {c s i : M} (h : ContextOK c) (g : S s <ₚ F c)
    (a : i <ₚ depth c (S s)) : wfM (pushM c s) (membership s i) ≠ Z := by
  have l := lowerValid g
  rw [membership,wfMem,ctxWidth]
  have v : hasM (pushM c s) s (pairN s Z) ≠ Z :=
    var0Has (by rw [ctxWidth];exact l) (by rw [depthHit h l];exact leSucc (leZ _))
  rw [hasSet,ctxWidth,depthMiss h (ltNe (show s <ₚ S s from leR _))]
  exact ⟨⟨g,v⟩,⟨g,a⟩,rfl⟩

theorem formComprehension {c s a : M} (h : ContextOK c) (g : S s <ₚ F c)
    (u : wfM (pushM c s) a ≠ Z) : wfM c (comprehension s a) ≠ Z := by
  have k : S s <ₚ F (pushM c (S s)) := by rw [ctxWidth];exact g
  refine formEx g (formAll (lowerValid k) (formIff (formMember (ctxOK h _) k ?_) ?_))
  · rw [depthHit h g];exact leSucc (leZ _)
  · rw [pushComm h]
    exact liftWf _ _ (ctxOK h _) u

theorem formExtension {c s : M} (h : ContextOK c) (g : S s <ₚ F c) :
    wfM c (extension s) ≠ Z := by
  let b := pushM c (S s)
  let d := pushM b (S s)
  have hb : ContextOK b := ctxOK h _
  have hd : ContextOK d := ctxOK hb _
  have gb : S s <ₚ F b := by unfold b;rw [ctxWidth];exact g
  have gd : S s <ₚ F d := by unfold d;rw [ctxWidth];exact gb
  have i : O <ₚ depth d (S s) := by
    unfold d;rw [depthHit hb gb];unfold b;rw [depthHit h g]
    exact leSucc (leSucc (leZ _))
  have j : Z <ₚ depth d (S s) := leTrans (leStep _) i
  refine formAll g (formAll gb (formImp
    (formAll (lowerValid gd) (formIff (formMember hd gd i) (formMember hd gd j)))
    (formEq gd ?_ (var0Has gd j))))
  rw [hasSet];exact ⟨⟨gd,i⟩,rfl⟩

theorem formInduction {c a : M} (h : ContextOK c) (g : Z <ₚ F c)
    (w : wfM (pushM c Z) a ≠ Z) : wfM c (inductionFm a) ≠ Z := by
  have base : hasM c Z (lit (term (.num .zero))) ≠ Z := by
    simp only [term,num,litPair,show (lit 0:M) = Z from rfl,show (lit 1:M) = O from rfl]
    rw [hasNum,wfZero];exact ⟨g,rfl⟩
  have step : hasM (pushM c Z) Z (lit (term (.num (.succ (.var 0))))) ≠ Z := by
    simp only [term,num,litPair,show (lit 0:M) = Z from rfl]
    rw [hasNum,wfSucc,wfVar,ctxWidth,depthHit h g]
    exact ⟨⟨g,leSucc (leZ _)⟩,rfl⟩
  exact formImp (instantiate h base w)
    (formImp (formAll g (formImp w (instantiate (ctxOK h _) step
      (liftWf Z O (ctxOK h _) w)))) (formAll g w))

#print axioms formComprehension
#print axioms formExtension
#print axioms formInduction
end Aperture.PRA.Finite.Checker
