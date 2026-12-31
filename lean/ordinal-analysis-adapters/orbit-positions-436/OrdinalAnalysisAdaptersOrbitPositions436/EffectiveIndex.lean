import OrdinalAnalysisAdaptersOrbitPositions436.RawValidity
import OrdinalAnalysisAdaptersOrbitPositions436.CollapseEffective
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code uncode code_uncode uncode_code code_arg_lt code_tail_lt pair_strict)
open Aperture.Batch (decoded encoded)
open Aperture.Bridge Aperture.Code

/-- Recursive isomorphism onto a decidable numerical subset of one common
PR-compared first-order syntax. This is the exact source-tag domain, including
the decorated endpoint; no rank or global well-foundedness is asserted. -/
structure RecursivePositionMap (I:Index) where
  forward : Nat→Nat
  reverse : Nat→Option Nat
  domain : Nat→Bool
  forwardComp : Computable forward
  reverseComp : Computable reverse
  domainComp : Computable domain
  exactImage : ∀ k,domain k=true↔∃ n,I.valid n=true∧forward n=k
  leftInv : ∀ n,I.valid n=true→ reverse (forward n)=some n
  rightInv : ∀ k,domain k=true→∃ n,I.valid n=true∧reverse k=some n∧forward n=k
  orderExact : ∀ a b,I.valid a=true→I.valid b=true→
    (test positionComparePR (forward a) (forward b)=1↔I.before a b=true)

def Effective.positionMap {I:Index}{e:Encoding I}(E:Effective e)(H:RecursiveIndex I):
    RecursivePositionMap I where
  forward n:=(e.encode n).code
  reverse:=E.rawDecode
  domain:=E.accept
  forwardComp:=E.encodeComp
  reverseComp:=E.decodeComp
  domainComp:=E.acceptComp H.validComp
  exactImage:=E.acceptExact
  leftInv n h:=by rw [E.exactDecode,e.exactInverse _ h]
  rightInv k h:=by
    obtain ⟨n,hn,rfl⟩:=(E.acceptExact _).mp h
    exact ⟨n,hn,by rw [E.exactDecode,e.exactInverse _ hn],rfl⟩
  orderExact:=e.numericOrder

theorem RecursivePositionMap.fundamental {I:Index}(M:RecursivePositionMap I)
    (s:Nat→Nat)(a:Nat)(hc:Computable s)(ha:I.valid a=true)
    (hs:∀ n,I.valid (s n)=true∧I.before (s n) a=true)
    (cover:∀ b,I.valid b=true→I.before b a=true→∃ n,I.before b (s n)=true):
    Computable (M.forward∘s)∧
    (∀ n,M.domain (M.forward (s n))=true∧test positionComparePR (M.forward (s n)) (M.forward a)=1)∧
    (∀ k,M.domain k=true→test positionComparePR k (M.forward a)=1→
      ∃ n,test positionComparePR k (M.forward (s n))=1):=by
  refine ⟨M.forwardComp.comp hc,?_,?_⟩
  · intro n
    exact ⟨(M.exactImage _).mpr ⟨_,(hs n).1,rfl⟩,(M.orderExact _ _ (hs n).1 ha).mpr (hs n).2⟩
  · intro k hk h
    obtain ⟨b,hb,rfl⟩:=(M.exactImage _).mp hk
    obtain ⟨n,hn⟩:=cover b hb ((M.orderExact _ _ hb ha).mp h)
    exact ⟨n,(M.orderExact _ _ hb (hs n).1).mpr hn⟩

/-- Complete operator-level effective index interface. In the orbit case
the jointly recursive member conversion is supplied by the pure iteration,
rather than inferring a uniform algorithm from pointwise existence. -/
structure EffectiveIndex where
  index:Index
  encoding:Encoding index
  effective:Effective encoding
  recursive:RecursiveIndex index

def EffectiveIndex.zero:EffectiveIndex:=⟨zeroIndex,zeroEncoding,zeroEffective,zeroRecursive⟩
def EffectiveIndex.one:EffectiveIndex:=⟨oneIndex,oneEncoding,oneEffective,oneRecursive⟩

def EffectiveIndex.add (a b:EffectiveIndex):EffectiveIndex:=
  ⟨sumIndex a.index b.index,sumEncoding a.encoding b.encoding,sumEffective a.effective b.effective,
    sumRecursive a.recursive b.recursive⟩

def EffectiveIndex.collapse (a:EffectiveIndex):EffectiveIndex:=
  ⟨collapseIndex a.index,collapseEncoding a.encoding,collapseEffective a.effective,collapseRecursive a.recursive⟩

def EffectiveIndex.orbit (I:Nat→EffectiveIndex)
    (hv:Computable₂ (fun i n=>(I i).index.valid n))
    (hb:Computable (fun p:Nat×Nat×Nat=>(I p.1).index.before p.2.1 p.2.2))
    (ht:Computable (fun i=>(I i).index.bottom))
    (hd:Computable₂ (fun i n=>(I i).effective.rawDecode n))
    (he:Computable₂ (fun i n=>((I i).encoding.encode n).code)):EffectiveIndex:=
  ⟨orbitIndex (fun i=>(I i).index),orbitEncoding (fun i=>(I i).encoding),
    orbitEffective _ _ (fun i k=>(I i).effective.exactDecode k) hd he,orbitRecursive _ hv hb ht⟩

def EffectiveIndex.positions (a:EffectiveIndex):RecursivePositionMap a.index:=
  a.effective.positionMap a.recursive

#print axioms EffectiveIndex.collapse
#print axioms EffectiveIndex.orbit
#print axioms Effective.positionMap
end NativeLongAsk.OrderSemantic.OrbitPosition
