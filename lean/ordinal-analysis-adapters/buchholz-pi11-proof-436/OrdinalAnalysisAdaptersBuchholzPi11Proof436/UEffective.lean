import OrdinalAnalysisAdaptersBuchholzPi11Proof436.UObjectCapability
import OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursiveABI

set_option autoImplicit false
namespace ParameterFreeReaders.ObjectID.Named
open Aperture.Batch Aperture.KB Aperture.Bridge Aperture.Code
open ParameterFreeReaders.Buchholz ParameterFreeReaders.Buchholz.Relative
open OrdinalAnalysis OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open OrdinalAnalysisAdaptersParameterFree436
open Aperture.Graded.PrimitiveDescent.Index

theorem rawGeneratedPRBit (N n : Nat) : test rawGeneratedPR N n=0 ∨ test rawGeneratedPR N n=1 := by
  classical
  unfold test rawGeneratedPR
  simp only [runFour,runThree]
  let v:=eval4 generatedBody n (eval3 (table2PR generatedBody) n N 0) N 0
  change v=0 ∨ v=1
  have e : v=if RawGenerated N (uncode n) then 1 else 0 := by unfold v; rw [table2Eval,generatedTableExact]
  rw [e]
  split <;> simp

theorem imagePRBit (N t : Nat) : test imagePR N t=0 ∨ test imagePR N t=1 := by
  unfold test imagePR nodeIndex nodeTail nodeArg
  simp only [runChoose,runOne,runPred,runFirst,runSecond,runTwo]
  let v := if t=0 then 0 else if (Aperture.Batch.decode (t-1)).1=0 then
    if (Aperture.Batch.decode (Aperture.Batch.decode (t-1)).2).2=0 then
      test rawGeneratedPR N (Aperture.Batch.decode (Aperture.Batch.decode (t-1)).2).1 else 0 else 0
  change v=0 ∨ v=1
  unfold v
  split <;> try exact Or.inl rfl
  split <;> try exact Or.inl rfl
  split <;> try exact Or.inl rfl
  exact rawGeneratedPRBit _ _

def uLegalPR (N : Nat) : PR 1 := two imagePR (constant N) (.proj 0)

theorem uLegalPREval (N t : Nat) : unary (uLegalPR N) t=test imagePR N t := by
  unfold unary uLegalPR
  simp only [runTwo,runConstant,test]
  rfl

theorem uWellOrdered (N : Nat) : WellOrderedNotation (uNotation N) where
  irrefl := by
    intro a _ h
    exact Buchholz.irrefl _ ((uBeforeMeaning N a a).mp h)
  trans := by
    intro a b c _ _ _ h h'
    exact (uBeforeMeaning N a c).mpr (Buchholz.trans ((uBeforeMeaning N a b).mp h) ((uBeforeMeaning N b c).mp h'))
  total := by
    intro a b _ _
    rcases trichotomy (uncode a) (uncode b) with h|h|h
    · exact Or.inr (Or.inl ((uBeforeMeaning N a b).mpr h))
    · exact Or.inl ((code_uncode a).symm.trans ((congrArg code h).trans (code_uncode b)))
    · exact Or.inr (Or.inr ((uBeforeMeaning N b a).mpr h))
  wf := by
    constructor
    let f : (uNotation N).order.Carrier→(cutNotation (imageIndex N) 1).order.Carrier :=
      fun a=>⟨a.val,(cutValidPRExact _ _ _).mpr (by
        have h:=imageDomainInCut N (uncode a.val) ((uLegalMeaning N a.val).mp a.property)
        unfold cutDomain at h
        rw [uncode_code] at h
        exact h)⟩
    exact Subrelation.wf (fun h=>h) (InvImage.wf f ((cutWellOrdered _ _ (by unfold imageIndex; omega)).wf.wf))

def uComparePR (N : Nat) : PR 1 :=
  let a:=one first (.proj 0)
  let b:=one second (.proj 0)
  chooseZero (one (uLegalPR N) a) .zero
    (chooseZero (one (uLegalPR N) b) .zero (two comparePR a b))

theorem uCompareEval (N p : Nat) :
    unary (uComparePR N) p=
      if test imagePR N (Aperture.Batch.decode p).1=0 then 0
      else if test imagePR N (Aperture.Batch.decode p).2=0 then 0
      else test comparePR (Aperture.Batch.decode p).1 (Aperture.Batch.decode p).2 := by
  unfold unary uComparePR
  simp only [runChoose,runOne,runFirst,runSecond,runTwo]
  change (if unary (uLegalPR N) (Aperture.Batch.decode p).1=0 then 0 else
    if unary (uLegalPR N) (Aperture.Batch.decode p).2=0 then 0 else _)=_
  rw [uLegalPREval,uLegalPREval]
  rfl

theorem uCompareBit (N p : Nat) : unary (uComparePR N) p=0 ∨ unary (uComparePR N) p=1 := by
  rw [uCompareEval,comparePRExact]
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · cases beforeCode (Aperture.Batch.decode p).1 (Aperture.Batch.decode p).2 <;> simp

theorem uCompareExact (N p : Nat) :
    unary (uComparePR N) p=1 ↔
    test imagePR N (Aperture.Batch.decode p).1=1 ∧
    test imagePR N (Aperture.Batch.decode p).2=1 ∧
    test comparePR (Aperture.Batch.decode p).1 (Aperture.Batch.decode p).2=1 := by
  rw [uCompareEval]
  rcases imagePRBit N (Aperture.Batch.decode p).1 with ha|ha <;>
    rcases imagePRBit N (Aperture.Batch.decode p).2 with hb|hb <;> simp [ha,hb]

@[instance_reducible] def uEffective (N : Nat) : EffectiveWellOrderedNotation (uNotation N) abi where
  toWellOrderedNotation := uWellOrdered N
  encoding := naturalEncoding
  pairDecoding := pairDecode
  decision := {
    legalIndex := serialFast (uLegalPR N)
    compareIndex := serialFast (uComparePR N)
    legalCheck := check_fastSerial _
    compareCheck := check_fastSerial _
    legalBit := fun p=>by rw [denote_fastSerial,uLegalPREval]; exact imagePRBit N p
    compareBit := fun p=>by rw [denote_fastSerial]; exact uCompareBit N p
    legalExact := by
      intro p
      rw [denote_fastSerial,uLegalPREval]
      unfold rawLegal naturalEncoding uNotation OrdinalNotation.ofOrder
      simp
    compareExact := by
      intro p
      rw [denote_fastSerial,uCompareExact]
      unfold rawBefore naturalEncoding pairDecode uNotation OrdinalNotation.ofOrder
      simp [decodeFast_eq]
      cases Aperture.Batch.decode p with
      | mk a b=>
        simp
        constructor
        · intro h; exact ⟨a,b,⟨rfl,rfl⟩,h⟩
        · rintro ⟨x,y,⟨rfl,rfl⟩,h⟩
          exact h
  }

#print axioms uEffective
end ParameterFreeReaders.ObjectID.Named
