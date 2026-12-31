import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.CostCanonicalLeafEmbedding
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace FiniteTrace.LazyFlat
open Aperture.Bridge Aperture.Code Aperture.Batch
open OrdinalAnalysis
open StructuralMajorant FiniteTrace.OperatorCertificate
open ClassicalBuchholz.DecoratedWordNumeric
open FiniteOrderAnalysis.HenkinCostAccessibility (certSourceCode Accepted0)
open FiniteTrace.LazyNumeric
noncomputable section

theorem sumHost (A C : PR 3) (p i j a b : Nat) :
    host3 (costSumPR A C) p (encode i a) (encode j b) =
      if i<j then 1 else if i=j then
        if j=0 then host3 A p a b else host3 C p a b else 0 := by
  change (costSumPR A C).eval (cons p (cons (encode i a) (cons (encode j b) Fin.elim0)))=_
  unfold costSumPR
  simp only [runLt,runEq,runChoose,runOne,runFirst,runSecond,runInc,runThree,PR.eval,cons,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 3)=Fin.succ 0 by rfl,
    show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,decoded]
  rfl

theorem naturalHost (p a b : Nat) (h : a<b) : host3 costNaturalPR p a b=1 := by
  change costNaturalPR.eval (cons p (cons a (cons b Fin.elim0)))=1
  rw [costNaturalPR,runLt]
  simp [PR.eval,cons,h,runInc]
  exact h

def embedRoster (c : Cert) (v : Nat) : List Cert→Nat
  | []=>0
  | e::es=>if c=e then encode 0 v else encode 1 (embedRoster c v es)

theorem rosterEmbedSame (r : PR 3) (p : Nat) (cs : List Cert) (c : Cert) (a b : Nat)
    (hc : c∈cs) (h : host3 (costBlockPR (certSourceCode c) r) p a b=1) :
    host3 (costRosterPR r (cs.map certSourceCode)) p (embedRoster c a cs) (embedRoster c b cs)=1 := by
  induction cs with
  | nil=>contradiction
  | cons e es ih=>
    by_cases eq:c=e
    · subst e
      simp only [embedRoster,ite_eq_left rfl,List.map_cons,costRosterPR,sumHost]
      exact (sumHost (costBlockPR (certSourceCode c) r) (costRosterPR r (es.map certSourceCode)) p 0 0 a b).trans (by simpa using h)
    · have hm : c∈es := by simpa [eq] using hc
      simp only [embedRoster,ite_eq_right eq,List.map_cons,costRosterPR,sumHost]
      simpa using ih hm

theorem rosterEmbedStrict (r : PR 3) (p : Nat) (cs : List Cert) (c d : Cert) (a b : Nat)
    (sorted : cs.Pairwise (fun e f=>operatorLT e f∨e=f))
    (hc : c∈cs) (hd : d∈cs) (lt : operatorLT c d) :
    host3 (costRosterPR r (cs.map certSourceCode)) p (embedRoster c a cs) (embedRoster d b cs)=1 := by
  induction cs with
  | nil=>contradiction
  | cons e es ih=>
    rw [List.pairwise_cons] at sorted
    by_cases ec:c=e
    · subst e
      have ne : d≠c := fun e=>operatorIrrefl c (e ▸ lt)
      simp [embedRoster,ne,costRosterPR,sumHost]
    · have hm : c∈es := by simpa [ec] using hc
      by_cases ed:d=e
      · subst d
        rcases sorted.1 c hm with h|h
        · exact False.elim (operatorIrrefl c (operatorTrans lt h))
        · exact False.elim (ec h.symm)
      · have hn : d∈es := by simpa [ed] using hd
        simp only [embedRoster,ite_eq_right ec,ite_eq_right ed,List.map_cons,costRosterPR,sumHost]
        simpa using ih sorted.2 hm hn

variable {r : PR 3} {par : Nat} {lin : HostLinear r par}

def fixedCutEmbed (N : Nat) (a : CanonicalFull (hostOrder r par lin) 0) : Nat :=
  match a with
  | .inl n=>encode 0 n
  | .inr p=>encode 1 (embedRoster (operator p.label) (labelPayload p) (sortedRoster N))

theorem fixedCutStrict (N : Nat) (a b : CanonicalFull (hostOrder r par lin) 0)
    (ha : canonicalCut N a) (hb : canonicalCut N b) (h : canonicalFullLT a b) :
    host3 (costCutPR r ((sortedRoster N).map certSourceCode)) par (fixedCutEmbed N a) (fixedCutEmbed N b)=1 := by
  cases a with
  | inl a=>
    cases b with
    | inl b=>
      simp only [fixedCutEmbed,costCutPR,sumHost]
      exact naturalHost _ _ _ h
    | inr b=>simp [fixedCutEmbed,costCutPR,sumHost]
  | inr a=>
    cases b with
    | inl b=>contradiction
    | inr b=>
      have ca := sortedRosterComplete N ha (acceptedLabel a)
      have cb := sortedRosterComplete N hb (acceptedLabel b)
      simp only [fixedCutEmbed,costCutPR,sumHost]
      rcases labelOperatorCases a b h with h|e
      · exact rosterEmbedStrict r par _ _ _ _ _ (sortedRosterPairwise N) ca cb h
      · have hh := labelSameOperatorStrict a b e h
        rw [←e]
        exact rosterEmbedSame r par _ _ _ _ ca hh

#print axioms fixedCutStrict
end
end FiniteTrace.LazyFlat

namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinRelativeWordOrder
open ClassicalBuchholz.DecoratedWordNumeric
open FiniteTrace.LazyFlat
open Aperture.PRA (O at3)
noncomputable section
variable {B : Base}

/-- The explicit finite roster comparator used in fixedCutStrict is
internally well-founded in every eligible source model whenever its
incoming PR support order is internally linear and well-founded. -/
theorem exactGradeZeroCutSource (N : Nat) {R : Q B→Q B→Prop}
    (rv : BinaryVisible B R) (wf : NoBad B R) (lin : RelativeCompare.LinearBase R)
    (r : PR 3) (p : Q B) (hb : ∀ a b,R a b↔at3 r p a b=O) :
    NoBad B (fun y x=>at3 (costCutPR r ((sortedRoster N).map certSourceCode)) p y x=O) :=
  costCutWF rv wf lin r p hb (sortedRoster N) (fun _c h=>(sortedRosterSound N h).2)

#print axioms exactGradeZeroCutSource
end
end FiniteOrderAnalysis.HenkinCostAccessibility
