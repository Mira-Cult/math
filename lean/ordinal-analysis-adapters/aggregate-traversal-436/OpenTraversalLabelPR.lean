import OpenTraversalPrefixPR

/-! Actual full-support trace labels for the prefix functor, with a
literal primitive-recursive admission and finite pair comparison
table. The label codec retains the arity, exact structural address and
unique least flat traversal receipt. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis
open NativeLongAsk.ReceiptProofPlan.Numeric
open TraversalPositionHost TraversalPosition TraversalPathHost TraversalPath
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB Aperture.MarkerAddress

attribute [local irreducible] prefixReceiptPR fullSupportPR flatLabelPR
set_option maxHeartbeats 100000 in
theorem flatLabelRawSound {g n r : Nat} (hr : unary (flatLabelPR g n) r=1) :
    ∃ a : Address, labelAddress r=some a ∧
      PrefixFlat g n (labelArity r) (decode (decode r).2).2 a ∧ fullCheck (labelArity r) a=true := by
  let k:=(decode r).1
  let c:=(decode (decode r).2).1
  let p:=(decode (decode r).2).2
  have e : encode k (encode c p)=r := by unfold k c p;rw [encoded,encoded]
  have h : unary (prefixReceiptPR g n) r=1 := by
    unfold flatLabelPR unary at hr
    rw [andTrue] at hr
    exact hr.1
  rw [←e,prefixReceiptPRExact] at h
  obtain ⟨a,ha,hA⟩:=prefixDataAddress h
  have hr' : unary (flatLabelPR g n) (encode k (encode a.code p))=1 := by rwa [ha,e]
  obtain ⟨_,hf⟩:=(flatLabelCodeExact g n k a p).mp hr'
  refine ⟨a,?_,hA,hf⟩
  unfold labelAddress
  change Address.decode c=some a
  rw [←ha,Address.decodeCode]

theorem flatLabelRawExact (g n r : Nat) :
    unary (flatLabelPR g n) r=1 ↔
      ∃ a : Address, labelAddress r=some a ∧
      PrefixFlat g n (labelArity r) (decode (decode r).2).2 a ∧ fullCheck (labelArity r) a=true := by
  constructor
  · exact flatLabelRawSound
  · rintro ⟨a,ha,hA,hf⟩
    have e : labelCode (labelArity r) a (decode (decode r).2).2=r := labelRecode ha
    rw [←e]
    exact (flatLabelCodeExact _ _ _ _ _).mpr ⟨hA,hf⟩

theorem flatLabelCanonExists {g n k : Nat} {a : Address}
    (h : PrefixAdmits g n k a) (hf : fullCheck k a=true) :
    ∃ r,unary (flatLabelPR g n) (labelCode k a r)=1 := by
  obtain ⟨r,hr⟩:=(prefixFlatCanon _ _ _ _).mpr h
  exact ⟨r,(flatLabelCodeExact _ _ _ _ _).mpr ⟨hr,hf⟩⟩

theorem flatLabelCanonUnique {g n k : Nat} {a : Address} {r s : Nat}
    (h : unary (flatLabelPR g n) (labelCode k a r)=1)
    (hs : unary (flatLabelPR g n) (labelCode k a s)=1) : r=s :=
  prefixFlatUnique ((flatLabelCodeExact _ _ _ _ _).mp h).1 ((flatLabelCodeExact _ _ _ _ _).mp hs).1

def flatLabelPairPR : PR 4 :=
  let a:=one first (one second (.proj 0:PR 4))
  let b:=one first (one second (.proj 1:PR 4))
  two addressComparePR (two relabelAddressPR a (.proj 2)) (two relabelAddressPR b (.proj 3))

attribute [local irreducible] relabelAddressPR addressComparePR
theorem flatLabelPairExact (k l : Nat) (a b : Address) (r s : Nat) (w z : List Nat) :
    eval4 flatLabelPairPR (labelCode k a r) (labelCode l b s) (pack w) (pack z)=1 ↔
      Address.before (relabel (fun i=>(w[i]?).getD 0) a) (relabel (fun i=>(z[i]?).getD 0) b)=true := by
  unfold eval4 flatLabelPairPR
  simp only [runTwo,runOne,runFirst,runSecond,labelCode,decoded]
  let xs:=cons (encode k (encode a.code r)) (cons (encode l (encode b.code s)) (cons (pack w) (cons (pack z) Fin.elim0)))
  have h₀ : (PR.proj 0:PR 4).eval xs=encode k (encode a.code r):=rfl
  have h₁ : (PR.proj 1:PR 4).eval xs=encode l (encode b.code s):=rfl
  have h₂ : (PR.proj 2:PR 4).eval xs=pack w:=rfl
  have h₃ : (PR.proj 3:PR 4).eval xs=pack z:=rfl
  rw [h₀,h₁,h₂,h₃,decoded,decoded,decoded,decoded]
  change test addressComparePR (test relabelAddressPR a.code (pack w)) (test relabelAddressPR b.code (pack z))=1 ↔ _
  rw [relabelAddressPRExact,relabelAddressPRExact,addressComparePRExact]
  cases Address.before (relabel (fun i=>(w[i]?).getD 0) a) (relabel (fun i=>(z[i]?).getD 0) b) <;> decide

#print axioms flatLabelRawExact
#print axioms flatLabelCanonUnique
#print axioms flatLabelPairExact
end NativeLongAsk.OrderSemantic.OpenAggregate
