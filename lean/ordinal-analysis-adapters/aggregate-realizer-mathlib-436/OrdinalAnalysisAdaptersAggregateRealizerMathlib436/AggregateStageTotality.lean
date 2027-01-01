import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AggregateCandidateComputability
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AggregateFormationRoster

/-! Exact recursive synthesis of every actual finite-stage term.
Premises are grouped by the original rule roster, preserving the
actual right-associated join expression. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk OrderPotential OrderFormation OrdinalAnalysis
open NativeQuery.NativeSyntaxPrimcodable
open scoped NativeQuery.NativeSyntaxPrimcodable

abbrev Slots := List (Option Term)

def gatherCandidates (s : Signature) : List Shape→Slots→Slots
  | [],_=>[]
  | r::rs,xs=>candidate s r xs::gatherCandidates s rs (xs.drop (premises s r).length)

theorem gatherCandidatesExact (s : Signature) (rs : List Shape) (xs : Slots) :
    Aggregate.fold (joinAt s) (gatherCandidates s rs xs)=combineCandidates s rs xs := by
  induction rs generalizing xs with
  | nil=>rfl
  | cons r rs ih=>simp only [gatherCandidates,Aggregate.fold,combineCandidates,ih]

def consumeStep (s : Signature) (st : Slots×Slots) (r : Shape) : Slots×Slots :=
  (st.1.drop (premises s r).length,candidate s r st.1::st.2)

theorem consumeExact (s : Signature) (rs : List Shape) (xs acc : Slots) :
    ((rs.foldl (consumeStep s) (xs,acc)).2).reverse =
      acc.reverse++gatherCandidates s rs xs := by
  induction rs generalizing xs acc with
  | nil=>simp [gatherCandidates]
  | cons r rs ih=>simp [List.foldl_cons,consumeStep,ih,gatherCandidates]

attribute [local irreducible] candidate premises joinAt

theorem consumeStepComputable :
    Computable (fun p : Signature×(Slots×Slots)×Shape=>consumeStep p.1 p.2.1 p.2.2) := by
  let T := Signature×(Slots×Slots)×Shape
  have hs : Computable (fun p:T=>p.1) := Computable.fst
  have hr : Computable (fun p:T=>p.2.2) := Computable.snd.comp Computable.snd
  have hx : Computable (fun p:T=>p.2.1.1) := Computable.fst.comp (Computable.fst.comp Computable.snd)
  have ha : Computable (fun p:T=>p.2.1.2) := Computable.snd.comp (Computable.fst.comp Computable.snd)
  have hlen := Primrec.list_length.to_comp.comp (premisesComputable.comp hs hr)
  have hc : Computable (fun p:T=>candidate p.1 p.2.2 p.2.1.1) :=
    candidateComputable.comp (hs.pair (hr.pair hx))
  exact (Primrec.list_drop.to_comp.comp hlen hx).pair (Primrec.list_cons.to_comp.comp hc ha)

#print axioms consumeStepComputable

abbrev GatherInput := Signature×List Shape×Slots
def consumeQuery (p : GatherInput×(Slots×Slots)×Shape) : Signature×(Slots×Slots)×Shape :=
  (p.1.1,p.2)
theorem consumeQueryPrim : Primrec consumeQuery :=
  (Primrec.fst.comp Primrec.fst).pair Primrec.snd
theorem consumeQueryComputable :
    Computable (fun p=>consumeStep (consumeQuery p).1 (consumeQuery p).2.1 (consumeQuery p).2.2) :=
  consumeStepComputable.comp consumeQueryPrim.to_comp
theorem consumeFoldStepComputable :
    Computable (fun p : GatherInput×(Slots×Slots)×Shape=>consumeStep p.1.1 p.2.1 p.2.2) :=
  consumeQueryComputable.of_eq fun _=>rfl

theorem gatherCandidatesComputable :
    Computable (fun p : Signature×List Shape×Slots=>gatherCandidates p.1 p.2.1 p.2.2) := by
  let T := Signature×List Shape×Slots
  have H : Computable (fun p:T=>p.2.1.foldl (consumeStep p.1) (p.2.2,[])) :=
    Computable.listFoldl (fun p:T=>p.2.1) (fun p=>(p.2.2,[])) (fun p=>consumeStep p.1)
      (Computable.fst.comp Computable.snd) ((Computable.snd.comp Computable.snd).pair (Computable.const []))
      consumeFoldStepComputable
  exact (Primrec.list_reverse.to_comp.comp (Computable.snd.comp H)).of_eq fun p=>by
    simpa using consumeExact p.1 p.2.1 p.2.2 []

#print axioms gatherCandidatesComputable

abbrev MergeInput := Signature×Option Term×Option Term
def mergeRight (a : MergeInput×Term) : Option Term :=
  match a.1.2.2 with
  | none=>some a.2
  | some b=>some (joinAt a.1.1 a.2 b)
def mergeQuery (p : (MergeInput×Term)×Term) : Signature×Term×Term :=
  (p.1.1.1,p.1.2,p.2)
theorem mergeQueryPrim : Primrec mergeQuery :=
  (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
    ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
theorem mergeRightComputable : Computable mergeRight :=
  (Computable.option_casesOn (Computable.snd.comp (Computable.snd.comp Computable.fst) : Computable (fun a:MergeInput×Term=>a.1.2.2))
    (Primrec.option_some.to_comp.comp Computable.snd)
    (Primrec.option_some.to_comp.comp (joinAtComputable.comp mergeQueryPrim.to_comp)).to₂).of_eq
      fun a=>by cases h:a.1.2.2 <;> simp [mergeRight,mergeQuery,h]

theorem mergeComputable :
    Computable (fun p : MergeInput=>Aggregate.merge (joinAt p.1) p.2.1 p.2.2) :=
  (Computable.option_casesOn (Computable.fst.comp Computable.snd : Computable (fun a:MergeInput=>a.2.1))
    (Computable.snd.comp Computable.snd) mergeRightComputable.to₂).of_eq fun a=>by
      cases h:a.2.1 <;> cases e:a.2.2 <;> simp [mergeRight,Aggregate.merge,h,e]

#print axioms mergeComputable

theorem foldReverse {A : Type} (join : A→A→A) (xs : List (Option A)) :
    Aggregate.fold join xs = xs.reverse.foldl (fun acc x=>Aggregate.merge join x acc) none := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [Aggregate.fold,List.reverse_cons,List.foldl_append,←ih]

def mergeFoldQuery (p : (Signature×Slots)×Option Term×Option Term) : MergeInput :=
  (p.1.1,p.2.2,p.2.1)
theorem mergeFoldQueryPrim : Primrec mergeFoldQuery :=
  (Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.snd).pair (Primrec.fst.comp Primrec.snd))
theorem mergeFoldStepComputable :
    Computable (fun p : (Signature×Slots)×Option Term×Option Term=>Aggregate.merge (joinAt p.1.1) p.2.2 p.2.1) :=
  mergeComputable.comp mergeFoldQueryPrim.to_comp

theorem foldJoinComputable :
    Computable (fun p : Signature×Slots=>Aggregate.fold (joinAt p.1) p.2) := by
  have H : Computable (fun p : Signature×Slots=>p.2.reverse.foldl
      (fun acc x=>Aggregate.merge (joinAt p.1) x acc) none) :=
    Computable.listFoldl (fun p:Signature×Slots=>p.2.reverse) _ _
      (Primrec.list_reverse.to_comp.comp Computable.snd) (Computable.const none)
      mergeFoldStepComputable
  exact H.of_eq fun p=>(foldReverse (joinAt p.1) p.2).symm

#print axioms foldJoinComputable

theorem combineCandidatesComputable :
    Computable (fun p : Signature×List Shape×Slots=>combineCandidates p.1 p.2.1 p.2.2) :=
  (foldJoinComputable.comp (Computable.fst.pair gatherCandidatesComputable)).of_eq
    fun p=>gatherCandidatesExact p.1 p.2.1 p.2.2

def combineQuery (p : Input×Slots) : Signature×List Shape×Slots :=
  (p.1.2.2,roster p.1.1 p.1.2.1 p.1.2.2,p.2)
theorem combineQueryComputable : Computable combineQuery :=
  (Computable.snd.comp (Computable.snd.comp Computable.fst)).pair
    ((rosterComputable.comp Computable.fst).pair Computable.snd)

theorem combineQueryResultComputable :
    Computable (fun p=>combineCandidates (combineQuery p).1 (combineQuery p).2.1 (combineQuery p).2.2) :=
  combineCandidatesComputable.comp combineQueryComputable
theorem combineComputable : Computable₂ combine :=
  combineQueryResultComputable.of_eq fun _=>rfl


#print axioms combineComputable

theorem actualOpenStageTermComputable :
    Computable (fun p : Nat×Nat=>OpenAggregate.openStageTerm p.1 p.2) :=
  openStageTermComputable dependenciesComputable combineComputable

theorem actualSemanticTermComputable :
    Computable (fun p : Input×Nat=>((semanticAlgebra p.1.1).synth p.1.2.1 p.2 p.1.2.2).map (fun a=>a.term)) :=
  (erasedStageComputable dependenciesComputable combineComputable).of_eq
    fun p=>erasedStageExact p.1.1 p.1.2.1 p.2 p.1.2.2

#print axioms actualOpenStageTermComputable
#print axioms actualSemanticTermComputable
end NativeLongAsk.OrderSemantic.ErasedSynthesis
