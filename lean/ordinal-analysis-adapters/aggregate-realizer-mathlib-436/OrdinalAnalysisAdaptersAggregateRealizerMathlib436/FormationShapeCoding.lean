import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AggregateJoinComputability
import NativeAnnotationErasure

/-! The exact original annotation-erased shape is encoded by a
canonical native term with trivial annotations. This keeps type
abstraction and specialization nodes, as required by source shape
matching. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk NativeQuery.NativeAnnotationErasure
open scoped NativeQuery.NativeSyntaxPrimcodable
open NativeQuery.NativeSyntaxPrimcodable

def shapeTerm : NativeQuery.NativeAnnotationErasure.Shape→Term
  | .var i=>.var i
  | .lam b=>.lam (.var 0) (shapeTerm b)
  | .app a b=>.app (shapeTerm a) (shapeTerm b)
  | .gen b=>.gen .star (shapeTerm b)
  | .spec b=>.spec (shapeTerm b) (.var 0)
  | .ask b=>.ask (shapeTerm b)

theorem shapeTermExact (s : NativeQuery.NativeAnnotationErasure.Shape) :
    shape (shapeTerm s)=s := by induction s <;> simp [shapeTerm,shape, *]

def skeleton (t : Term) : Term := shapeTerm (shape t)

theorem skeletonEq (a b : Term) : skeleton a=skeleton b ↔ shape a=shape b := by
  constructor
  · intro h
    simpa only [skeleton,shapeTermExact] using congrArg shape h
  · intro h; simp only [skeleton,h]

def skeletonJoin (p : _root_.Unit×Term) (xs : List Term) : Term :=
  let (tag,i,_,_,_,_):=termFields p.2
  let x:=termSlot xs 0
  let y:=termSlot xs 1
  if tag=0 then .var i else if tag=1 then .lam (.var 0) x else
    if tag=2 then .app x y else if tag=3 then .gen .star x else
    if tag=4 then .spec x (.var 0) else .ask x

theorem skeletonJoinComputable : Computable₂ skeletonJoin := by
  let T := (_root_.Unit×Term)×List Term
  have F := termFieldsPrim.comp (Primrec.snd.comp Primrec.fst : Primrec (fun p:T=>p.1.2))
  have ht := Primrec.fst.comp F
  have hi := (Primrec.fst.comp Primrec.snd).comp F
  have hx := (termSlotPrim.comp (Primrec.snd : Primrec (fun p:T=>p.2)) (Primrec.const 0)).to_comp
  have hy := (termSlotPrim.comp (Primrec.snd : Primrec (fun p:T=>p.2)) (Primrec.const 1)).to_comp
  exact computableIte (Primrec.eq.comp ht (Primrec.const 0)).decide.to_comp (termVarPR.to_comp.comp hi.to_comp)
    (computableIte (Primrec.eq.comp ht (Primrec.const 1)).decide.to_comp (lamC (Computable.const (Ty.var 0)) hx)
      (computableIte (Primrec.eq.comp ht (Primrec.const 2)).decide.to_comp (appC hx hy)
        (computableIte (Primrec.eq.comp ht (Primrec.const 3)).decide.to_comp (genC (Computable.const Kind.star) hx)
          (computableIte (Primrec.eq.comp ht (Primrec.const 4)).decide.to_comp (specC hx (Computable.const (Ty.var 0)))
            (termAskPrim.to_comp.comp hx)))))

theorem skeletonComputable : Computable skeleton := by
  have H := termStructuralComputable (binder:=id) Computable.id (.var 0) skeletonJoin skeletonJoinComputable
    (fun p:_root_.Unit×Term=>skeleton p.2) (fun p=>by rcases p with ⟨u,t⟩; cases t <;> rfl)
  exact H.comp ((Computable.const ()).pair Computable.id)

theorem skeletonMatchComputable : Computable₂ (fun a b : Term=>decide (shape a=shape b)) := by
  have H := Primrec.beq.to_comp.comp (skeletonComputable.comp Computable.fst) (skeletonComputable.comp Computable.snd)
  exact H.of_eq fun p=>by rw [Bool.eq_iff_iff]; simp [skeletonEq]

#print axioms skeletonComputable
#print axioms skeletonMatchComputable
end NativeLongAsk.OrderSemantic.ErasedSynthesis
