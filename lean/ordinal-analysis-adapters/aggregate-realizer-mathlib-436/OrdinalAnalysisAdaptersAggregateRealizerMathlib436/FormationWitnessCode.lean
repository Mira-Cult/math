import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AggregateTermTransforms
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AggregateFormationCoding
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.ExecutableWitness

/-! Exact numerical builders for the existing executable witness
algebra. Their output is literal Mathlib Code syntax, not a substitute
semantic rank evaluator. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk OrderFormation
open Nat.Partrec.Code
open scoped NativeQuery.NativeSyntaxPrimcodable
open NativeQuery.NativeSyntaxPrimcodable

abbrev K := actualWitnessConstants

theorem witnessLookupComputable : Computable (witnessLookupWith K) := by
  have h := Computable.nat_rec (Computable.id : Computable (id:Nat→Nat)) (Computable.const (.comp .left K.predecessor : RCode))
    (show Computable₂ (fun (_:Nat) (p:Nat×RCode)=>Nat.Partrec.Code.comp p.2 (.comp .right K.predecessor)) from
      (primrec₂_comp.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const _)).to₂)
  exact h.of_eq fun n=>by induction n with
    | zero=>rfl
    | succ n ih=>exact congrArg (fun c=>Nat.Partrec.Code.comp c (.comp .right K.predecessor)) ih

def codeSlot (xs : List RCode) (i : Nat) : RCode := (xs[i]?).getD .zero
theorem codeSlotPrim : Primrec₂ codeSlot :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd) (Primrec.const (Nat.Partrec.Code.zero))

def witnessTypeJoin (p : _root_.Unit×Ty) (xs : List RCode) : RCode :=
  let (tag,i,_,_,_):=fields p.2
  let x:=codeSlot xs 0
  let y:=codeSlot xs 1
  if tag=0 then witnessLookupWith K i else
  if tag=1 then .comp K.arrow y else
  if tag=2 then .comp K.all (K.closure.curry (Encodable.encode x)) else
  if tag=3 then K.closure.curry (Encodable.encode x) else
  .comp K.apply (.pair x y)

theorem witnessTypeJoinComputable : Computable₂ witnessTypeJoin := by
  let T := (_root_.Unit×Ty)×List RCode
  have F := fieldsPrim.comp (Primrec.snd.comp Primrec.fst : Primrec (fun p:T=>p.1.2))
  have tag := Primrec.fst.comp F
  have i := (Primrec.fst.comp Primrec.snd).comp F
  have x : Primrec (fun p:T=>codeSlot p.2 0) := codeSlotPrim.comp Primrec.snd (Primrec.const 0)
  have y : Primrec (fun p:T=>codeSlot p.2 1) := codeSlotPrim.comp Primrec.snd (Primrec.const 1)
  have curry := primrec₂_curry.comp (Primrec.const K.closure) (Primrec.encode.comp x)
  exact computableIte (Primrec.eq.comp tag (Primrec.const 0)).decide.to_comp
    (witnessLookupComputable.comp i.to_comp)
    (computableIte (Primrec.eq.comp tag (Primrec.const 1)).decide.to_comp
      (primrec₂_comp.to_comp.comp (Computable.const K.arrow) y.to_comp)
      (computableIte (Primrec.eq.comp tag (Primrec.const 2)).decide.to_comp
        (primrec₂_comp.to_comp.comp (Computable.const K.all) curry.to_comp)
        (computableIte (Primrec.eq.comp tag (Primrec.const 3)).decide.to_comp curry.to_comp
          (primrec₂_comp.to_comp.comp (Computable.const K.apply) (primrec₂_pair.to_comp.comp x.to_comp y.to_comp)))))

theorem witnessTypeComputable : Computable (witnessTypeWith K) := by
  have H := typeStructuralComputable (binder:=id) Computable.id (.zero:RCode) witnessTypeJoin
    witnessTypeJoinComputable (fun p:_root_.Unit×Ty=>witnessTypeWith K p.2)
      (fun p=>by rcases p with ⟨u,t⟩; cases t <;> rfl)
  exact H.comp ((Computable.const ()).pair Computable.id)

def rawWitnessRule (p : Shape×List RCode) : RCode :=
  let (tag,i,_,_,a):=ruleFields p.1
  let x:=codeSlot p.2 0
  let y:=codeSlot p.2 1
  if tag=0 then .comp (witnessLookupWith K i) .right else
  if tag=1 then K.closure.curry (Encodable.encode (Nat.Partrec.Code.comp x K.termExtend)) else
  if tag=2 then .comp K.apply (.pair x y) else
  if tag=3 then K.closure.curry (Encodable.encode (Nat.Partrec.Code.comp x K.typeExtend)) else
  if tag=4 then .comp K.apply (.pair x (.comp (witnessTypeWith K a) .left)) else x

theorem rawWitnessRuleExact (s : Signature) (r : Shape) (cs : Fin (premises s r).length→RCode) :
    rawWitnessRule (r,List.ofFn cs)=formationWitnessWith K s r cs := by
  cases r <;> simp [rawWitnessRule,formationWitnessWith,ruleFields,premises,codeSlot]

theorem rawWitnessRuleComputable : Computable rawWitnessRule := by
  let T := Shape×List RCode
  have F := ruleFieldsPrim.comp (Primrec.fst : Primrec (fun p:T=>p.1))
  have tag := Primrec.fst.comp F
  have i := (Primrec.fst.comp Primrec.snd).comp F
  have a := (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp F
  have x : Primrec (fun p:T=>codeSlot p.2 0) := codeSlotPrim.comp Primrec.snd (Primrec.const 0)
  have y : Primrec (fun p:T=>codeSlot p.2 1) := codeSlotPrim.comp Primrec.snd (Primrec.const 1)
  have closure (c : RCode) : Primrec (fun p:T=>K.closure.curry (Encodable.encode (Nat.Partrec.Code.comp (codeSlot p.2 0) c))) :=
    primrec₂_curry.comp (Primrec.const _) (Primrec.encode.comp (primrec₂_comp.comp x (Primrec.const c)))
  exact computableIte (Primrec.eq.comp tag (Primrec.const 0)).decide.to_comp
    (primrec₂_comp.to_comp.comp (witnessLookupComputable.comp i.to_comp) (Computable.const Nat.Partrec.Code.right))
    (computableIte (Primrec.eq.comp tag (Primrec.const 1)).decide.to_comp (closure K.termExtend).to_comp
      (computableIte (Primrec.eq.comp tag (Primrec.const 2)).decide.to_comp
        (primrec₂_comp.to_comp.comp (Computable.const K.apply) (primrec₂_pair.to_comp.comp x.to_comp y.to_comp))
        (computableIte (Primrec.eq.comp tag (Primrec.const 3)).decide.to_comp (closure K.typeExtend).to_comp
          (computableIte (Primrec.eq.comp tag (Primrec.const 4)).decide.to_comp
            (primrec₂_comp.to_comp.comp (Computable.const K.apply) (primrec₂_pair.to_comp.comp x.to_comp
              (primrec₂_comp.to_comp.comp (witnessTypeComputable.comp a.to_comp) (Computable.const Nat.Partrec.Code.left)))) x.to_comp))))

theorem joinWitnessComputable : Computable (fun p : Bool×Ty×RCode=>joinWitnessWith K p.1 p.2.1 p.2.2) := by
  unfold joinWitnessWith
  have h := (Primrec.ite (Primrec.eq.comp (Primrec.fst : Primrec (fun p:Bool×Ty×RCode=>p.1)) (Primrec.const true))
    (Primrec.const (Nat.Partrec.Code.right)) (Primrec.const Nat.Partrec.Code.left)).to_comp
  exact primrec₂_comp.to_comp.comp (Computable.const K.apply) (primrec₂_pair.to_comp.comp
    (primrec₂_comp.to_comp.comp h (primrec₂_comp.to_comp.comp
      (witnessTypeComputable.comp (Computable.fst.comp Computable.snd)) (Computable.const Nat.Partrec.Code.left)))
    (Computable.snd.comp Computable.snd))

#print axioms witnessTypeComputable
#print axioms rawWitnessRuleExact
#print axioms rawWitnessRuleComputable
#print axioms joinWitnessComputable
end NativeLongAsk.OrderSemantic.ErasedSynthesis
