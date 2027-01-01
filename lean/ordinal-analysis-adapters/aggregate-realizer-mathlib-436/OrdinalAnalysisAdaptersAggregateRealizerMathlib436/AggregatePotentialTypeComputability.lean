import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AggregateTypeTransforms
import OrderPotentialTypes

/-! The actual dictionary type and potential type constructions are
total recursive by the original kind/type syntax codes. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk OrderPotential
open NativeLongAsk.ReceiptProofPlan.Numeric
open NativeQuery.NativeSyntaxPrimcodable
open scoped NativeQuery.NativeSyntaxPrimcodable

theorem kindArgPrim : Primrec kindArg := decodeKindPrim.comp (leftPrim.comp Primrec.encode)
theorem kindResPrim : Primrec kindRes := decodeKindPrim.comp (rightPrim.comp Primrec.encode)

theorem kindCodePrim : Primrec kindCode := Primrec.encode
theorem kindCodeArrPos (a b : Kind) : kindCode (.arr a b)>0 :=
  Nat.pos_of_ne_zero (by rw [kindCodeArr]; exact rawBin_ne_zero (kindCode a) (kindCode b) 1)
theorem kindChildDecrease (k l : Kind) (h : k≠.star) :
    (l=kindArg k ∨ l=kindRes k) → kindCode l<kindCode k := by
  cases k with
  | star=>contradiction
  | arr a b=>
    have H:=child_lt (kindCode (.arr a b)) (Nat.ne_of_gt (kindCodeArrPos ..))
    simp [kindArgExact,kindResExact,kindCodeArr] at H ⊢
    rintro (rfl|rfl)
    · exact H.1
    · exact H.2

def dictDeps (p : Kind×Ty) : List (Kind×Ty) :=
  if p.1=.star then [] else [(kindArg p.1,.var 0),(kindRes p.1,.app (p.2.ren (·+1)) (.var 0))]

def dictJoin (p : Kind×Ty) (xs : List Ty) : Ty :=
  if p.1=.star then .arr p.2 (.arr p.2 p.2) else
    .all (kindArg p.1) (.arr (tySlot xs 0) (tySlot xs 1))

theorem dictDepsDecrease (a b : Kind×Ty) (h : b∈dictDeps a) : kindCode b.1<kindCode a.1 := by
  unfold dictDeps at h
  split at h
  · simp at h
  · rename_i hne
    simp at h
    rcases h with rfl|rfl
    · exact kindChildDecrease _ _ hne (Or.inl rfl)
    · exact kindChildDecrease _ _ hne (Or.inr rfl)

theorem dictJoinExact (a : Kind×Ty) :
    dict a.1 a.2=dictJoin a ((dictDeps a).map (fun p=>dict p.1 p.2)) := by
  rcases a with ⟨k,t⟩
  cases k <;> simp [dict,dictDeps,dictJoin,kindArgExact,kindResExact,tySlot]

theorem dictDepsComputable : Computable dictDeps := by
  unfold dictDeps
  exact computableIte (Primrec.eq.comp Primrec.fst (Primrec.const Kind.star)).decide.to_comp
    (Computable.const [])
    (twoListPrim.to_comp.comp ((kindArgPrim.comp Primrec.fst).to_comp.pair (Computable.const (Ty.var 0)))
      ((kindResPrim.comp Primrec.fst).to_comp.pair
        (tyAppPrim.to_comp.comp (liftTyComputable.comp ((Computable.const 1).pair Computable.snd)) (Computable.const (Ty.var 0)))))

theorem dictJoinPrim : Primrec₂ dictJoin := by
  unfold dictJoin
  have t : Primrec (fun p : (Kind×Ty)×List Ty=>p.1.2) := Primrec.snd.comp Primrec.fst
  have x : Primrec (fun p : (Kind×Ty)×List Ty=>tySlot p.2 0) := tySlotPrim.comp Primrec.snd (Primrec.const 0)
  have y : Primrec (fun p : (Kind×Ty)×List Ty=>tySlot p.2 1) := tySlotPrim.comp Primrec.snd (Primrec.const 1)
  exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const Kind.star))
    (arrPR.comp t (arrPR.comp t t))
    (allPR.comp (kindArgPrim.comp (Primrec.fst.comp Primrec.fst)) (arrPR.comp x y))

theorem dictComputable : Computable₂ dict :=
  FiniteBranchingFold.structuralComputable dictDeps (fun _=>.var 0) dictJoin
    dictDepsComputable (Computable.const _) dictJoinPrim.to_comp (fun p=>kindCode p.1)
    (kindCodePrim.to_comp.comp Computable.fst) _ dictDepsDecrease dictJoinExact

def potentialJoin (p : _root_.Unit×Ty) (xs : List Ty) : Ty :=
  let (tag,i,k,_,_):=fields p.2
  let x:=tySlot xs 0
  let y:=tySlot xs 1
  if tag=0 then .var i else
  if tag=1 then .arr x y else
  if tag=2 then .all k (.arr (dict k (.var 0)) x) else
  if tag=3 then .lam k x else .app x y

theorem potentialJoinExact (a : _root_.Unit×Ty) :
    potential a.2=potentialJoin a ((tyDeps id a).map (fun b=>potential b.2)) := by
  rcases a with ⟨_,t⟩
  cases t <;> rfl

theorem potentialJoinComputable : Computable₂ potentialJoin := by
  let T := (_root_.Unit×Ty)×List Ty
  have F := fieldsPrim.comp (Primrec.snd.comp Primrec.fst : Primrec (fun x:T=>x.1.2))
  have ht := Primrec.fst.comp F
  have hi := (Primrec.fst.comp Primrec.snd).comp F
  have hk := (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp F
  have hx : Primrec (fun p:T=>tySlot p.2 0) := tySlotPrim.comp Primrec.snd (Primrec.const 0)
  have hy : Primrec (fun p:T=>tySlot p.2 1) := tySlotPrim.comp Primrec.snd (Primrec.const 1)
  exact computableIte (Primrec.eq.comp ht (Primrec.const 0)).decide.to_comp (tyVarPrim.to_comp.comp hi.to_comp)
    (computableIte (Primrec.eq.comp ht (Primrec.const 1)).decide.to_comp (arrPR.to_comp.comp hx.to_comp hy.to_comp)
      (computableIte (Primrec.eq.comp ht (Primrec.const 2)).decide.to_comp
        (allPR.to_comp.comp hk.to_comp (arrPR.to_comp.comp
          (dictComputable.comp hk.to_comp (Computable.const (Ty.var 0))) hx.to_comp))
        (computableIte (Primrec.eq.comp ht (Primrec.const 3)).decide.to_comp
          (tyLamPrim.to_comp.comp hk.to_comp hx.to_comp) (tyAppPrim.to_comp.comp hx.to_comp hy.to_comp))))

theorem potentialComputable : Computable potential :=
  (typeStructuralComputable (binder:=id) Computable.id (.var 0) potentialJoin potentialJoinComputable _
    potentialJoinExact).comp ((Computable.const ()).pair Computable.id)

#print axioms dictComputable
#print axioms potentialComputable
end NativeLongAsk.OrderSemantic.ErasedSynthesis
