import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.FormationTermRoster

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk OrderFormation OrdinalAnalysis FiniteBranchingFold
open scoped NativeQuery.NativeSyntaxPrimcodable

abbrev RosterState := List (List Term)×List Term

def termRosterConsume (s : Signature) (st : RosterState) (r : Shape) : RosterState :=
  let m:=(premises s r).length
  (st.1.drop m,st.2++(Aggregate.listChoices (st.1.take m)).map (fun cs=>sourceAssemble (r,cs)))

theorem termRosterConsumeExact (s : Signature) (rs : List Shape) (xs : List (List Term)) (acc : List Term) :
    (rs.foldl (termRosterConsume s) (xs,acc)).2=acc++combineTerms s rs xs := by
  induction rs generalizing xs acc with
  | nil=>simp [combineTerms]
  | cons r rs ih=>simp [List.foldl_cons,termRosterConsume,ih,combineTerms,List.append_assoc]

theorem termRosterConsumeComputable :
    Computable (fun p : Signature×RosterState×Shape=>termRosterConsume p.1 p.2.1 p.2.2) := by
  let T := Signature×RosterState×Shape
  have hs : Computable (fun p:T=>p.1) := Computable.fst
  have hr : Computable (fun p:T=>p.2.2) := Computable.snd.comp Computable.snd
  have hx : Computable (fun p:T=>p.2.1.1) := Computable.fst.comp (Computable.fst.comp Computable.snd)
  have ha : Computable (fun p:T=>p.2.1.2) := Computable.snd.comp (Computable.fst.comp Computable.snd)
  have hlen := Primrec.list_length.to_comp.comp (premisesComputable.comp hs hr)
  have htake := Primrec.list_take.to_comp.comp hlen hx
  have hc : Computable (fun p:T=>Aggregate.listChoices (p.2.1.1.take (premises p.1 p.2.2).length)) :=
    Aggregate.listChoicesComputable.comp htake
  have H : Computable (fun p:T=>(Aggregate.listChoices (p.2.1.1.take (premises p.1 p.2.2).length)).map
      (fun cs=>sourceAssemble (p.2.2,cs))) :=
    mapComputable _ _ hc (sourceAssemblePrim.to_comp.comp ((hr.comp Computable.fst).pair Computable.snd)).to₂
  exact (Primrec.list_drop.to_comp.comp hlen hx).pair (Primrec.list_append.to_comp.comp ha H)

attribute [local irreducible] termRosterConsume roster combineTerms

abbrev RosterInput := Input×List (List Term)
def termRosterConsumeQuery (p : RosterInput×RosterState×Shape) : Signature×RosterState×Shape :=
  (p.1.1.2.2,p.2)
theorem termRosterConsumeQueryPrim : Primrec termRosterConsumeQuery :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair Primrec.snd

theorem termRosterConsumeQueryComputable :
    Computable (fun p=>termRosterConsume (termRosterConsumeQuery p).1 (termRosterConsumeQuery p).2.1 (termRosterConsumeQuery p).2.2) :=
  termRosterConsumeComputable.comp termRosterConsumeQueryPrim.to_comp

theorem termRosterFoldStepComputable :
    Computable (fun p : RosterInput×RosterState×Shape=>termRosterConsume p.1.1.2.2 p.2.1 p.2.2) :=
  termRosterConsumeQueryComputable.of_eq fun _=>rfl

attribute [local irreducible] termRosterStep

theorem termRosterStepComputable : Computable₂ termRosterStep := by
  let T := RosterInput
  have R : Computable (fun p:T=>roster p.1.1 p.1.2.1 p.1.2.2) := rosterComputable.comp Computable.fst
  have h : Computable (fun p:T=>(roster p.1.1 p.1.2.1 p.1.2.2).foldl
      (termRosterConsume p.1.2.2) (p.2,[])) :=
    Computable.listFoldl (fun p:T=>roster p.1.1 p.1.2.1 p.1.2.2)
      (fun p:T=>(p.2,([]:List Term))) (fun p=>termRosterConsume p.1.2.2) R
      (Computable.snd.pair (Computable.const [])) termRosterFoldStepComputable
  exact (Computable.snd.comp h).of_eq fun p=>by simpa only [termRosterStep,List.nil_append] using termRosterConsumeExact p.1.2.2 _ p.2 []

def termRosterQuery (p : Nat×Nat×Nat×Signature) : Input×Nat :=
  ((p.1,p.2.1,p.2.2.2),p.2.2.1)
theorem termRosterQueryPrim : Primrec termRosterQuery :=
  (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))

theorem termRosterComputable :
    Computable (fun p : Nat×Nat×Nat×Signature=>termRoster p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have H : Computable (fun p:Input×Nat=>FiniteBranchingFold.evaluate dependencies (fun _:Input=>([]:List Term)) termRosterStep p.2 p.1) :=
    evaluateComputable dependencies (fun _:Input=>([]:List Term)) termRosterStep
      dependenciesComputable (Computable.const []) termRosterStepComputable
  have J := H.comp termRosterQueryPrim.to_comp
  exact J.of_eq fun _=>rfl

#print axioms termRosterComputable
end NativeLongAsk.OrderSemantic.ErasedSynthesis
