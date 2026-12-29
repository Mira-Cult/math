import NativeChurchSubstitution
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

theorem modelLeTrans {x y z : Q B} (h : x ≤ y) (h' : y ≤ z) : x ≤ z :=
  (praLeBridge _ _).mp (Aperture.PRA.leTrans ((praLeBridge _ _).mpr h) ((praLeBridge _ _).mpr h'))

theorem closedTmMonotone (t d e d' e' : Q B) (hd : d ≤ d') (he : e ≤ e')
    (hc : TmClosed t d e) : TmClosed t d' e' :=
  ⟨fun _ _ h1 h2 => hc.1 _ _ (modelLeTrans hd h1) (modelLeTrans he h2),
   fun _ h => hc.2.1 _ (modelLeTrans hd h),
   fun _ h => hc.2.2 _ (modelLeTrans he h)⟩

def ChurchFamilyRel (a : Q B) (C D : Nat) :=
    TyClosed a Aperture.PRA.Z ∧ ClosedCandidate (B:=B) C ∧
    ∃ E : Nat, ClosedArrEq (B:=B) C C E ∧ ClosedArrEq (B:=B) E E D

def churchFamily (B : Base) : PolyFamily B (.set .nat) where
  rel := ChurchFamilyRel
  witness rich ta c d := by
    apply Form.conj
    · exact witnessTyClosed rich ta (Term.fixed rich Aperture.PRA.Z)
    · apply Form.conj
      · exact witnessClosedCandidate rich c
      · apply Form.some (s:=.set .nat) B.enough
        exact Form.conj (witnessClosedArrEq (fun t n => (rich t n).old) c.old c.old (Atom.fresh _ _))
          (witnessClosedArrEq (fun t n => (rich t n).old) (Atom.fresh _ _) (Atom.fresh _ _) d.old)

def ChurchCandidate (C : Nat) : Prop := ClosedPolyEq (churchFamily B) C

theorem churchCandidateExists (B : Base) : ∃ C, ChurchCandidate (B:=B) C :=
  closedPolyExists (churchFamily B) B.enough

theorem churchCandidateClosed (C : Nat) (hC : ChurchCandidate (B:=B) C) : ClosedCandidate (B:=B) C :=
  closedPolyClosed _ _ hC

theorem closedIterateCandidate (C E : Nat) (hE : ClosedArrEq (B:=B) C C E)
    (f a : Q B) (hf : CValue f) (ha : CValue a)
    (hfm : setMem B E f) (ham : setMem B C a) (k : Q B) :
    Canon .term (iterateApp k f a) ∧ CComp C (iterateApp k f a) := by
  obtain ⟨F,hF⟩ := arrCandidateC (B:=B) C C
  exact iterateCandidate C F hF f a hf ha ((hF f).mpr ((hE f).mp hfm).1) ham k

theorem numBodyShape (k : Q B) :
    numBody (iterBuild k) = ctor2 (Aperture.PRA.lit 275) (ctor2 (Aperture.PRA.lit 1) (iterBuild k) 1) 1 := rfl

theorem tySubNumBody (s k u : Q B) (hs : Canon .ty s) (hu : Canon .term u)
    (h : TmTySubN s (numBody (iterBuild k)) u Aperture.PRA.Z) :
    u = ctor2 (ctor2 s s 1) (ctor2 s (iterBuild k) 1) 1 := by
  rw [numBodyShape] at h
  obtain ⟨v,w,cv,cw,eq,hv,hw⟩ := tmTySubLamView _ _ _ _ _ hu h
  obtain ⟨v',w',cv',cw',eq',hv',hw'⟩ := tmTySubLamView _ _ _ _ _ cw hw
  rw [lit275ArrowN,litOneVarN] at hv
  obtain ⟨x,y,cx,cy,ev,hx,hy⟩ := tySubArrowView _ _ _ _ _ cv hv
  rw [litOneVarN] at hv'
  have hx' := tySubZeroVar _ _ hs cx hx
  have hy' := tySubZeroVar _ _ hs cy hy
  have hv'' := tySubZeroVar _ _ hs cv' hv'
  have hw'' := tySubIterFixed _ _ _ _ cw' hw'
  rw [eq,ev,eq',hx',hy',hv'',hw'']

theorem churchInner (C E : Nat) (_hC : ClosedCandidate (B:=B) C) (hE : ClosedArrEq (B:=B) C C E)
    (s f k : Q B) (hs : Canon .ty s) (hsc : TyClosed s Aperture.PRA.Z)
    (hfm : setMem B E f) : CComp E (ctor2 s (iterateApp k f (varN Aperture.PRA.Z)) 1) := by
  have hf := closedArrClosed C C E hE f hfm
  have hc := canonIterate f (varN Aperture.PRA.Z) hf.1.1 (canonTermVar _) k
  have hf' := closedTmMonotone f Aperture.PRA.Z Aperture.PRA.Z (Aperture.PRA.lit 1) Aperture.PRA.Z
    (zeroLe _) (leReflexive _) hf.2
  have hcl := closedIterate f (varN Aperture.PRA.Z) (Aperture.PRA.lit 1) Aperture.PRA.Z hf'
    (closedTmVar _ _ _ (Aperture.PRA.leR _)) k
  apply closedCompLam C C E hE _ (canonTermLam _ _ hs hc) (ctor2Tag _ _ _) (closedTmLam _ _ _ _ hsc hcl)
  intro a u ha ham hu hsub
  rw [ctor2Right] at hsub
  rw [subIterZero f a k u hf.2 ha.1 hu hsub]
  exact (closedIterateCandidate C E hE f a hf.1 ha hfm ham k).2

theorem churchOuter (C E D : Nat) (hC : ClosedCandidate (B:=B) C)
    (hE : ClosedArrEq (B:=B) C C E) (hD : ClosedArrEq (B:=B) E E D)
    (s k : Q B) (hs : Canon .ty s) (hsc : TyClosed s Aperture.PRA.Z) :
    CComp D (ctor2 (ctor2 s s 1) (ctor2 s (iterBuild k) 1) 1) := by
  have hv := canonTermLam _ _ (canonTyArrow _ _ hs hs) (canonTermLam _ _ hs (canonIter k))
  have hc := closedTmLam _ _ _ _ (closedTyBinary 1 (.inl rfl) _ _ _ hsc hsc)
    (closedTmLam _ _ _ _ hsc (closedIter k Aperture.PRA.Z))
  apply closedCompLam E E D hD _ hv (ctor2Tag _ _ _) hc
  intro f u hf hfm hu hsub
  rw [ctor2Right] at hsub
  obtain ⟨w,cw,eq,hw⟩ := tmSubLamView _ _ _ _ _ _ hu hsub
  have hf' := closedArrClosed C C E hE f hfm
  rw [eq,subIterOne f k w hf'.2 cw hw]
  exact churchInner C E hC hE s f k hs hsc hfm

/-- All actual Church replies, including nonstandard internal numerals,
belong to the closed polymorphic numeral candidate of the source theory.
This proof uses the actual native substitution checker, not an external
termination argument or a uniform bound on the numeral. -/
theorem churchAdequacy (C : Nat) (hC : ChurchCandidate (B:=B) C) (k : Q B) :
    setMem B C (numN (iterBuild k)) := by
  have hcf := canonNum (B:=B) k
  have hf : tagN (numN (iterBuild k)) = Aperture.PRA.lit 3 := ctor2Tag _ _ _
  have hv : CValue (numN (iterBuild k)) := ⟨hcf,.inr hf⟩
  have hc := closedNum k
  apply compValueMember C _ _ hv
  apply closedPolyGen (churchFamily B) B.enough C hC _ hcf hf hc
  intro s hs A D hF u hu hsub
  change ChurchFamilyRel s A D at hF
  obtain ⟨hsc,hA,E,hE,hD⟩ := hF
  change TmTySubN s (l (r (ctor2 Aperture.PRA.Z (numBody (iterBuild k)) 3))) u Aperture.PRA.Z at hsub
  rw [ctor2Right] at hsub
  rw [tySubNumBody s k u hs hu hsub]
  exact churchOuter A E D hA hE hD s k hs hsc

theorem churchTaskAdequacy (C : Nat) (hC : ChurchCandidate (B:=B) C)
    (k a : Q B) (ha : Canon .term a) (ht : ChurchTask k a) : setMem B C a := by
  rw [churchCanonicalUnique k a ha ht]
  exact churchAdequacy C hC k

/-- Complete canonical ask candidate clause with no numeral-relatedness
premise: Church adequacy is derived, not assumed. -/
theorem churchAsk (C D E : Nat) (hC : ChurchCandidate (B:=B) C)
    (hE : ClosedArrEq (B:=B) C D E) (f : Q B) (hf : CComp E f) : AskedC D f :=
  closedCompAsk C D E hE (churchTaskAdequacy C hC) f hf

#print axioms churchAdequacy
#print axioms churchTaskAdequacy
#print axioms churchAsk
end
end NativeLongAsk.FinitePlan.Numeric
