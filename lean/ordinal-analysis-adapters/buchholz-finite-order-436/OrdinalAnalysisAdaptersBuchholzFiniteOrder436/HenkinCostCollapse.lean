import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostParamNumeric
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.CostFiniteRosterAt
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCombinedStock
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinCollapseNumericRules
open FiniteOrderAnalysis.HenkinCostAccessibility
open FiniteOrderAnalysis.HenkinDecoratedWords (Membership membershipExists)
open FiniteTrace.OperatorCertificate (Cert)
open FiniteTrace.LazyFlat (AcceptedAt sortedRosterAt sortedRosterSoundAt)
open ClassicalBuchholz.DecoratedWordNumeric
noncomputable section
variable {B : Base}

namespace Codes
def costBlock (e : Nat) : Codes := ⟨costSupportPR,fun _=>costValidPR e,costHistoryPR⟩
def costBlocks : List Nat→Codes
  | []=>empty
  | e::es=>sum (costBlock e) (costBlocks es)
def costCut (g N : Nat) : Codes := sum omega (costBlocks ((sortedRosterAt g N).map certSourceCode))
def costCombined (g N : Nat) : Codes := prefixed U (costCut g N)
def costComparator (g N : Nat) : PR 2 := finalPR (rule (costCombined g N))
def costAdmission (g N : Nat) : PR 1 := admissionPR (rule (costCombined g N))
end Codes

/-- A source-model parameter with literal numeric realization and
exact predetermined code. This keeps the finite assembly abstract
over source-visible witness names. -/
structure Realized (B : Base) (C : Codes) where
  param : Parameter B
  interpretation : NumericInterpretation param
  exact : codes interpretation=C

namespace Realized
def join {A C : Codes} (a : Realized B A) (c : Realized B C) :
    Realized B (Codes.sum A C) :=
  ⟨_,sum a.interpretation c.interpretation,by rw [sumCodes,a.exact,c.exact]⟩
def prepend {A C : Codes} (a : Realized B A) (c : Realized B C) :
    Realized B (Codes.prefixed A C) :=
  ⟨_,prefixSum a.interpretation c.interpretation,by rw [prefixCodes,a.exact,c.exact]⟩
def nil (B : Base) : Realized B Codes.empty := ⟨_,empty B,emptyCodes⟩
def naturals (B : Base) : Realized B Codes.omega := ⟨_,omega B,omegaCodes⟩
def u (T : ExposureTables B) (K : (boundSpec B).Scan) (E : (extSpec B).Scan) : Realized B Codes.U :=
  ⟨_,Literal.uNumeric T K E,uCodes T K E⟩
def cost (M : Membership B) (g : Nat) (bound : g+2≤B.level) (c : Cert) (h : AcceptedAt g c) :
    Realized B (Codes.costBlock (certSourceCode c)) := by
  let hc := closedGradeCertificateGood B g bound c (Classical.choose_spec h)
  exact ⟨_,costNumeric M (certSourceCode c) hc,rfl⟩

def costRoster (M : Membership B) (g : Nat) (bound : g+2≤B.level) :
    (cs : List Cert)→(∀ c∈cs,AcceptedAt g c)→Realized B (Codes.costBlocks (cs.map certSourceCode))
  | [],_=>nil B
  | c::cs,h=>join (cost M g bound c (h c List.mem_cons_self))
      (costRoster M g bound cs (fun b hb=>h b (List.mem_cons_of_mem _ hb)))
def typedCut (M : Membership B) (g N : Nat) (bound : g+2≤B.level) : Realized B (Codes.costCut g N) :=
  join (naturals B) (costRoster M g bound (sortedRosterAt g N) (fun _ h=>(sortedRosterSoundAt g N h).2))
def typedCombined (M : Membership B) (T : ExposureTables B) (K : (boundSpec B).Scan) (E : (extSpec B).Scan)
    (g N : Nat) (bound : g+2≤B.level) : Realized B (Codes.costCombined g N) :=
  prepend (u T K E) (typedCut M g N bound)

theorem wellFounded {C : Codes} (a : Realized B C) :
    NoBad B (FiniteOrderAnalysis.HenkinOrderProduct.below (finalPR (Codes.rule C))) := by
  have eq : a.interpretation.codeRule=Codes.rule C := by
    change Codes.rule (codes a.interpretation)=_
    rw [a.exact]
  have h:=finalNoBad a.interpretation
  rw [eq] at h
  exact h

end Realized

theorem typedCombinedNoBad (g N : Nat) (bound : g+2≤B.level) :
    NoBad B (FiniteOrderAnalysis.HenkinOrderProduct.below (Codes.costComparator g N)) := by
  let M:=Classical.choice (membershipExists (B:=B))
  let T : ExposureTables B := ⟨Classical.choice ((childrenSpec B).existsScan),
    Classical.choice ((exposureSpec B).existsScan),Classical.choice ((generatorSpec B).existsScan)⟩
  let K:=Classical.choice ((boundSpec B).existsScan)
  let E:=Classical.choice ((extSpec B).existsScan)
  exact (Realized.typedCombined M T K E g N bound).wellFounded

theorem typedCombinedStock (g N k : Nat) (bound : g+2≤k) :
    ∃ q : Pf,infer (Ctx.empty k) q=some ⟨[],[WO (formula (Codes.costComparator g N))]⟩ := by
  have hk:2≤k:=by omega
  exact noBadStock hk _ (fun M=>typedCombinedNoBad (B:=⟨k,hk,M⟩) g N bound)

#print axioms typedCombinedStock
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation
