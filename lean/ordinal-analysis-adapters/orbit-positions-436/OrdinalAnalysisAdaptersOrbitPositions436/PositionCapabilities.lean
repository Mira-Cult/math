import OrdinalAnalysisAdaptersOrbitPositions436.EffectiveIndex
import OrdinalAnalysis.Notation
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open OrdinalAnalysis Aperture.Bridge Aperture.Code

def indexOrder (I:Index):Order Nat where
  legal n:=I.valid n=true
  before a b:=I.before a b=true

def positionOrder {I:Index}(M:RecursivePositionMap I):Order Nat where
  legal n:=M.domain n=true
  before a b:=test positionComparePR a b=1

def RecursivePositionMap.sourceDecisions {I:Index} : DecisionOps (indexOrder I) where
  legalCheck:=I.valid
  lessCheck:=I.before
  legalExact _:=Iff.rfl
  lessExact _ _ _ _:=Iff.rfl

def RecursivePositionMap.positionDecisions {I:Index}(M:RecursivePositionMap I):
    DecisionOps (positionOrder M) where
  legalCheck:=M.domain
  lessCheck a b:=decide (test positionComparePR a b=1)
  legalExact _:=Iff.rfl
  lessExact _ _ _ _:=by simp [positionOrder]

def RecursivePositionMap.forwardCarrier {I:Index}(M:RecursivePositionMap I)
    (a:(indexOrder I).Carrier):(positionOrder M).Carrier:=
  ⟨M.forward a.val,(M.exactImage _).mpr ⟨a.val,a.property,rfl⟩⟩

theorem RecursivePositionMap.reverseSome {I:Index}(M:RecursivePositionMap I)
    (b:(positionOrder M).Carrier):(M.reverse b.val).isSome=true:=by
  obtain ⟨a,ha,he,hf⟩:=M.rightInv _ b.property
  rw [he];rfl

def RecursivePositionMap.inverseCarrier {I:Index}(M:RecursivePositionMap I)
    (b:(positionOrder M).Carrier):(indexOrder I).Carrier:=
  ⟨(M.reverse b.val).get (M.reverseSome b),by
    obtain ⟨a,ha,he,hf⟩:=M.rightInv _ b.property
    rw [Option.get_of_eq_some _ he]
    exact ha⟩

/-- The actual numerical source and its complete admissible Key image.
The inverse uses the executable decoder, not choice of an ordinal rank. -/
def RecursivePositionMap.orderIsomorphism {I:Index}(M:RecursivePositionMap I):
    Capability.Notation.OrderIsomorphism (indexOrder I) (positionOrder M) where
  forward:={
    embed:=M.forwardCarrier
    injective:=by
      intro a b h
      have h':M.forward a.val=M.forward b.val:=congrArg Subtype.val h
      have q:=congrArg M.reverse h'
      rw [M.leftInv _ a.property,M.leftInv _ b.property] at q
      exact Subtype.ext (Option.some.inj q)
    exact:=fun a b=>M.orderExact _ _ a.property b.property
  }
  inverse:=M.inverseCarrier
  leftInverse:=by
    intro a
    apply Subtype.ext
    change (M.reverse (M.forward a.val)).get _=a.val
    exact Option.get_of_eq_some _ (M.leftInv _ a.property)
  rightInverse:=by
    intro b
    apply Subtype.ext
    change M.forward ((M.reverse b.val).get _)=b.val
    obtain ⟨a,ha,he,hf⟩:=M.rightInv _ b.property
    rw [Option.get_of_eq_some _ he,hf]

def EffectiveIndex.positionIsomorphism (a:EffectiveIndex):
    Capability.Notation.OrderIsomorphism (indexOrder a.index) (positionOrder a.positions):=
  a.positions.orderIsomorphism
def EffectiveIndex.positionDecisionOps (a:EffectiveIndex):DecisionOps (positionOrder a.positions):=
  a.positions.positionDecisions

#print axioms RecursivePositionMap.orderIsomorphism
#print axioms EffectiveIndex.positionDecisionOps
end NativeLongAsk.OrderSemantic.OrbitPosition
