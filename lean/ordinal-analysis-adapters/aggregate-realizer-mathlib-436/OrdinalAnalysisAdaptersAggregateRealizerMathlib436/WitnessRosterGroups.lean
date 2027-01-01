import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.FormationTermRosterComputable
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.FormationWitnessTransport

/-! Generic grouping of a finite formation roster, retaining empty rule
slots and exact ordered Cartesian premise choices. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk OrderFormation OrdinalAnalysis FiniteBranchingFold
open scoped NativeQuery.NativeSyntaxPrimcodable

def choiceGroups {C : Type} (s : Signature) : List Shape→List (List C)→List (Shape×List (List C))
  | [],_=>[]
  | r::rs,xs=>let m:=(premises s r).length
    (r,Aggregate.listChoices (xs.take m))::choiceGroups s rs (xs.drop m)

def choiceGroupConsume {C:Type} (s : Signature)
    (st : List (List C)×List (Shape×List (List C))) (r : Shape) :
    List (List C)×List (Shape×List (List C)) :=
  let m:=(premises s r).length
  (st.1.drop m,(r,Aggregate.listChoices (st.1.take m))::st.2)

theorem choiceGroupConsumeExact {C:Type} (s : Signature) (rs : List Shape)
    (xs : List (List C)) (acc : List (Shape×List (List C))) :
    ((rs.foldl (choiceGroupConsume s) (xs,acc)).2).reverse = acc.reverse++choiceGroups s rs xs := by
  induction rs generalizing xs acc with
  | nil=>simp [choiceGroups]
  | cons r rs ih=>simp [List.foldl_cons,choiceGroupConsume,ih,choiceGroups,List.append_assoc]

theorem choiceGroupConsumeComputable {C : Type} [Primcodable C] :
    Computable (fun p : Signature×(List (List C)×List (Shape×List (List C)))×Shape=>choiceGroupConsume p.1 p.2.1 p.2.2) := by
  let T := Signature×(List (List C)×List (Shape×List (List C)))×Shape
  have hs : Computable (fun p:T=>p.1) := Computable.fst
  have hr : Computable (fun p:T=>p.2.2) := Computable.snd.comp Computable.snd
  have hx : Computable (fun p:T=>p.2.1.1) := Computable.fst.comp (Computable.fst.comp Computable.snd)
  have ha : Computable (fun p:T=>p.2.1.2) := Computable.snd.comp (Computable.fst.comp Computable.snd)
  have hlen := Primrec.list_length.to_comp.comp (premisesComputable.comp hs hr)
  have htake := Primrec.list_take.to_comp.comp hlen hx
  have hc : Computable (fun p:T=>Aggregate.listChoices (p.2.1.1.take (premises p.1 p.2.2).length)) :=
    Aggregate.listChoicesComputable.comp htake
  exact (Primrec.list_drop.to_comp.comp hlen hx).pair (Primrec.list_cons.to_comp.comp (hr.pair hc) ha)

abbrev GroupInput (C : Type) := Signature×List Shape×List (List C)
abbrev GroupState (C : Type) := List (List C)×List (Shape×List (List C))
def choiceGroupQuery {C : Type} (p : GroupInput C×GroupState C×Shape) : Signature×GroupState C×Shape :=
  (p.1.1,p.2)
theorem choiceGroupQueryPrim {C : Type} [Primcodable C] : Primrec (choiceGroupQuery (C:=C)) :=
  (Primrec.fst.comp Primrec.fst).pair Primrec.snd

theorem choiceGroupFoldStep {C : Type} [Primcodable C] :
    Computable (fun p : GroupInput C×GroupState C×Shape=>choiceGroupConsume p.1.1 p.2.1 p.2.2) := by
  have H := (choiceGroupConsumeComputable (C:=C)).comp choiceGroupQueryPrim.to_comp
  exact H.of_eq fun _=>rfl

attribute [local irreducible] choiceGroupConsume choiceGroups

theorem choiceGroupsComputable {C : Type} [Primcodable C] :
    Computable (fun p : GroupInput C=>choiceGroups p.1 p.2.1 p.2.2) := by
  let T := GroupInput C
  have H : Computable (fun p:T=>p.2.1.foldl (choiceGroupConsume p.1) (p.2.2,[])) :=
    Computable.listFoldl (fun p:T=>p.2.1) (fun p:T=>(p.2.2,[])) (fun p=>choiceGroupConsume p.1)
      (Computable.fst.comp Computable.snd) ((Computable.snd.comp Computable.snd).pair (Computable.const []))
      choiceGroupFoldStep
  exact (Primrec.list_reverse.to_comp.comp (Computable.snd.comp H)).of_eq fun p=>by
    simpa only [List.reverse_nil,List.nil_append] using choiceGroupConsumeExact p.1 p.2.1 p.2.2 []

theorem choiceGroupsExact {C : Type} {g : Nat} (s : Signature) (rs : List (Rule g s)) (f : Signature→List C) :
    choiceGroups s (rs.map Subtype.val) (rs.flatMap fun r=>(premises s r.val).map f) =
      rs.map (fun r=>(r.val,Aggregate.listChoices ((premises s r.val).map f))) := by
  induction rs with
  | nil=>simp [choiceGroups]
  | cons r rs ih=>
    simp only [List.map_cons,List.flatMap_cons,choiceGroups]
    have e : ((premises s r.val).map f).length=(premises s r.val).length := List.length_map _
    rw [List.take_left' e,List.drop_left' e,ih]

#print axioms choiceGroupsExact
#print axioms choiceGroupsComputable
end NativeLongAsk.OrderSemantic.ErasedSynthesis
