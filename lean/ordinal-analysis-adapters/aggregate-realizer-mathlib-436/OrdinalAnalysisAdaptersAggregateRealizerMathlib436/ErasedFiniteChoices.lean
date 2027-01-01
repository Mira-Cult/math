import OrdinalAnalysis.AggregateEnumeration
import ArithmeticCodingMathlib.FiniteBranchingFold

/-! Exact finite-product enumeration after erasing dependent slot
indices. Order and repeated alternatives are retained. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
namespace OrdinalAnalysis.Aggregate
def listChoices {A : Type} : List (List A)→List (List A)
  | []=>[[]]
  | x::xs=>x.flatMap fun a=>(listChoices xs).map (List.cons a)

theorem finiteChoicesMap {n : Nat} {A : Fin n→Type} {B : Type}
    (xs : (i : Fin n)→List (A i)) (f : (i : Fin n)→A i→B) :
    (finiteChoices xs).map (fun a=>List.ofFn fun i=>f i (a i))=
      listChoices (List.ofFn fun i=>(xs i).map (f i)) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    simp only [finiteChoices,List.map_flatMap,List.map_map,List.ofFn_succ,listChoices,List.flatMap_map]
    apply congrArg (List.flatMap · (xs 0))
    funext a
    have H := ih (fun i=>xs i.succ) (fun i=>f i.succ)
    rw [←H,List.map_map]
    apply List.map_congr_left
    intro c _
    rfl

open FiniteBranchingFold
variable {A : Type} [Primcodable A]
def choicesStep (xs : List (List A)) (l : List A) : List (List A) :=
  l.flatMap fun a=>xs.map (List.cons a)

theorem choicesStepComputable : Computable₂ (choicesStep : List (List A)→List A→List (List A)) := by
  unfold choicesStep
  exact (flatMapComputable (fun p:List (List A)×List A=>p.2)
    (fun p a=>p.1.map (List.cons a)) Computable.snd
    (mapComputable (fun p:(List (List A)×List A)×A=>p.1.1)
      (fun p b=>p.2::b) (Computable.fst.comp Computable.fst)
      (Primrec.list_cons.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)).to₂).to₂

omit [Primcodable A] in
theorem listChoicesFold (xs : List (List A)) :
    listChoices xs=xs.foldr (fun l ys=>choicesStep ys l) [[]] := by
  induction xs <;> simp [listChoices,choicesStep, *]

theorem listChoicesComputable : Computable (listChoices : List (List A)→List (List A)) := by
  have H : Computable (fun xs : List (List A)=>xs.reverse.foldl choicesStep [[]]) :=
    Computable.listFoldl List.reverse (fun _=>[[]]) (fun _=>choicesStep)
      Primrec.list_reverse.to_comp (Computable.const [[]]) (choicesStepComputable.comp
        (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))
  exact H.of_eq fun xs=>by rw [List.foldl_reverse,listChoicesFold]

#print axioms finiteChoicesMap
#print axioms listChoicesComputable
end OrdinalAnalysis.Aggregate
