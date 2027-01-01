import OrdinalAnalysisAdaptersAggregate436.OpenAggregateTraversal
import ArithmeticCodingMathlib.FiniteBranchingFold

/-! The actual aggregate synthesis is a bounded-depth recursion on
finite signature data. This erases dependent typing and semantic
witnesses, retaining the exact ordered alternatives and join terms. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk OrdinalAnalysis OrderFormation OrderPotential

abbrev Input := Nat × Nat × Signature

def roster (g b : Nat) (s : Signature) : List Shape :=
  (alternatives g b s).map Subtype.val

def dependencies (i : Input) : List Input :=
  (roster i.1 i.2.1 i.2.2).flatMap fun r =>
    (premises i.2.2 r).map fun s=>(i.1,i.2.1,s)

def candidate (s : Signature) (r : Shape) (xs : List (Option Term)) : Option Term :=
  (Aggregate.collect (fun i : Fin (premises s r).length=>(xs[i.val]?).getD none)).map
    (assemblePotential s r)

def combineCandidates (s : Signature) : List Shape → List (Option Term) → Option Term
  | [],_=>none
  | r::rs,xs=>Aggregate.merge (joinAt s) (candidate s r xs)
      (combineCandidates s rs (xs.drop (premises s r).length))

def combine (i : Input) (xs : List (Option Term)) : Option Term :=
  combineCandidates i.2.2 (roster i.1 i.2.1 i.2.2) xs

def erasedStage (g b n : Nat) (s : Signature) : Option Term :=
  FiniteBranchingFold.evaluate dependencies (fun _=>none) combine n (g,b,s)

theorem collectMap {n : Nat} {T : Fin n→Type} {U : Fin n→Type}
    (h : (i : Fin n)→T i→U i) (xs : (i : Fin n)→Option (T i)) :
    (Aggregate.collect xs).map (fun v i=>h i (v i)) =
      Aggregate.collect (fun i=>(xs i).map (h i)) := by
  induction n with
  | zero=>
    simp only [Aggregate.collect,Option.map_some]
    congr
    funext i;exact Fin.elim0 i
  | succ n ih=>
    unfold Aggregate.collect
    have e:=ih (fun i=>h i.succ) (fun i=>xs i.succ)
    rw [←e]
    cases e0 : xs 0 <;> cases Aggregate.collect (fun i : Fin n=>xs i.succ) <;> simp [e0]
    funext i
    refine Fin.cases ?_ (fun _=>?_) i <;> rfl

theorem candidateValues {g : Nat} {s : Signature} (r : Rule g s)
    (f : (s : Signature)→Option (SemanticPotential g s)) (rest : List (Option Term)) :
    ((semanticAlgebra g).candidate f r).map (fun p=>p.term) =
      candidate s r.val ((premises s r.val).map (fun q=>(f q).map (fun p=>p.term)) ++ rest) := by
  unfold candidate Aggregate.Algebra.candidate
  have e : (fun i : Fin (premises s r.val).length =>
      (((premises s r.val).map (fun q=>(f q).map (fun p=>p.term)) ++ rest)[i.val]?).getD none) =
      fun i=>(f ((premises s r.val).get i)).map (fun p=>p.term) := by
    funext i
    rw [List.getElem?_append_left (by simp),List.getElem?_map,List.getElem?_eq_getElem i.isLt]
    rfl
  rw [e,←collectMap]
  change (Option.map (fun p=>p.term) ((Aggregate.collect (fun i : Fin (premises s r.val).length=>f ((premises s r.val).get i))).map ((semanticAlgebra g).potential r))) = _
  cases c : Aggregate.collect (fun i : Fin (premises s r.val).length=>f ((premises s r.val).get i)) <;> rfl

theorem combineCandidatesExact {g : Nat} {s : Signature}
    (f : (s : Signature)→Option (SemanticPotential g s)) (rs : List (Rule g s)) :
    (Aggregate.fold ((semanticAlgebra g).join s)
      (rs.map ((semanticAlgebra g).candidate f))).map (fun p=>p.term) =
      combineCandidates s (rs.map Subtype.val)
        ((rs.flatMap fun r=> (premises s r.val).map (fun q=>(f q).map (fun p=>p.term)))) := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    simp only [List.map_cons,List.flatMap_cons,combineCandidates,Aggregate.fold]
    have he : (premises s r.val).length =
        ((premises s r.val).map (fun q=>(f q).map (fun p=>p.term))).length := by simp
    rw [he,List.drop_left,←ih,←candidateValues]
    cases ((semanticAlgebra g).candidate f r) <;>
      cases Aggregate.fold ((semanticAlgebra g).join s) (rs.map ((semanticAlgebra g).candidate f)) <;> rfl

theorem erasedStageExact (g b n : Nat) (s : Signature) :
    erasedStage g b n s = ((semanticAlgebra g).synth b n s).map (fun p=>p.term) := by
  induction n generalizing s with
  | zero=>rfl
  | succ n ih=>
    unfold erasedStage
    rw [FiniteBranchingFold.evaluate,Aggregate.Algebra.synth]
    change combine (g,b,s) ((dependencies (g,b,s)).map
      (fun i=>erasedStage i.1 i.2.1 n i.2.2)) = _
    unfold combine dependencies roster
    rw [combineCandidatesExact]
    congr 1
    simp only [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
    congr 1
    funext r
    apply List.map_congr_left
    intro q _
    exact ih q

theorem erasedOpenTermExact (g b : Nat) :
    erasedStage g b b OpenAggregate.openRoot = OpenAggregate.openStageTerm g b :=
  erasedStageExact g b b _

#print axioms erasedStageExact
end NativeLongAsk.OrderSemantic.ErasedSynthesis
