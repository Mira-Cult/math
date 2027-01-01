import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AggregateTypeSubstitution

/-! Native type transformation under term binders. Type substitution
acts on annotations and is lifted at type abstraction only. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk
open NativeQuery.NativeSyntaxPrimcodable
open scoped NativeQuery.NativeSyntaxPrimcodable

def termTypeDeps {P : Type} (bind : P→P) (a : P×Term) : List (P×Term) :=
  let (tag,_,_,_,x,y):=termFields a.2
  if tag=0 then [] else
  if tag=1 then [(a.1,y)] else
  if tag=2 then [(a.1,x),(a.1,y)] else
  if tag=3 then [(bind a.1,y)] else [(a.1,x)]

theorem termTypeDepsDecrease {P : Type} (bind : P→P) (a b : P×Term)
    (h : b∈termTypeDeps bind a) : termCode b.2<termCode a.2 := by
  rcases a with ⟨p,t⟩
  have H:=termChildCodesLt t
  cases t <;> simp [termTypeDeps,termFields,termTag] at h H ⊢
  all_goals rcases h with rfl|rfl <;> tauto

theorem termTypeDepsComputable {P : Type} [Primcodable P] {bind : P→P}
    (h : Computable bind) : Computable (termTypeDeps bind) := by
  let F := termFieldsPrim.comp (Primrec.snd : Primrec (fun x : P×Term=>x.2))
  have ht := Primrec.fst.comp F
  have ha := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).comp F
  have hb := (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).comp F
  exact computableIte (Primrec.eq.comp ht (Primrec.const 0)).decide.to_comp (Computable.const [])
    (computableIte (Primrec.eq.comp ht (Primrec.const 1)).decide.to_comp
      (oneListPrim.to_comp.comp (Computable.fst.pair hb.to_comp))
      (computableIte (Primrec.eq.comp ht (Primrec.const 2)).decide.to_comp
        (twoListPrim.to_comp.comp (Computable.fst.pair ha.to_comp) (Computable.fst.pair hb.to_comp))
        (computableIte (Primrec.eq.comp ht (Primrec.const 3)).decide.to_comp
          (oneListPrim.to_comp.comp ((h.comp Computable.fst).pair hb.to_comp))
          (oneListPrim.to_comp.comp (Computable.fst.pair ha.to_comp)))))

def rebuildWithType {P : Type} (f : P×Ty→Ty) (a : P×Term) (xs : List Term) : Term :=
  let (tag,i,k,t,_,_):=termFields a.2
  let x:=termSlot xs 0
  let y:=termSlot xs 1
  if tag=0 then .var i else
  if tag=1 then .lam (f (a.1,t)) x else
  if tag=2 then .app x y else
  if tag=3 then .gen k x else
  if tag=4 then .spec x (f (a.1,t)) else .ask x

theorem rebuildWithTypeComputable {P : Type} [Primcodable P] {f : P×Ty→Ty}
    (hf : Computable f) : Computable₂ (rebuildWithType f) := by
  let T := (P×Term)×List Term
  let F := termFieldsPrim.comp (Primrec.snd.comp Primrec.fst : Primrec (fun p:T=>p.1.2))
  have ht := Primrec.fst.comp F
  have hi := (Primrec.fst.comp Primrec.snd).comp F
  have hk := (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp F
  have ha := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp F
  have hx : Primrec (fun p:T=>termSlot p.2 0) := termSlotPrim.comp Primrec.snd (Primrec.const 0)
  have hy : Primrec (fun p:T=>termSlot p.2 1) := termSlotPrim.comp Primrec.snd (Primrec.const 1)
  have hA := hf.comp ((Computable.fst.comp Computable.fst).pair ha.to_comp)
  exact computableIte (Primrec.eq.comp ht (Primrec.const 0)).decide.to_comp
    (termVarPR.to_comp.comp hi.to_comp)
    (computableIte (Primrec.eq.comp ht (Primrec.const 1)).decide.to_comp (termLamPR.to_comp.comp hA hx.to_comp)
      (computableIte (Primrec.eq.comp ht (Primrec.const 2)).decide.to_comp (termAppPR.to_comp.comp hx.to_comp hy.to_comp)
        (computableIte (Primrec.eq.comp ht (Primrec.const 3)).decide.to_comp (termGenPR.to_comp.comp hk.to_comp hx.to_comp)
          (computableIte (Primrec.eq.comp ht (Primrec.const 4)).decide.to_comp (termSpecPR.to_comp.comp hx.to_comp hA)
            (termAskPrim.to_comp.comp hx.to_comp)))))

theorem termTypeStructuralComputable {P : Type} [Primcodable P]
    {bind : P→P} (hb : Computable bind)
    {ty : P×Ty→Ty} (hty : Computable ty) (f : P×Term→Term)
    (step : ∀ a,f a=rebuildWithType ty a ((termTypeDeps bind a).map f)) : Computable f :=
  FiniteBranchingFold.structuralComputable (termTypeDeps bind) (fun _=>.var 0) (rebuildWithType ty)
    (termTypeDepsComputable hb) (Computable.const _) (rebuildWithTypeComputable hty)
    (fun a=>termCode a.2) (termCodePrim.to_comp.comp Computable.snd) f
    (termTypeDepsDecrease bind) step

theorem termTyRenStep {P : Type} (r : P→Nat→Nat) (a : (Nat×P)×Term) :
    a.2.tyRen (liftRen r a.1) =
      rebuildWithType (fun p=>p.2.ren (liftRen r p.1)) a
        ((termTypeDeps renBinder a).map (fun b=>b.2.tyRen (liftRen r b.1))) := by
  rcases a with ⟨p,t⟩
  cases t <;> simp [Term.tyRen,rebuildWithType,termTypeDeps,termFields,termSlot,liftRenUnder]

theorem termTyRenComputable {P : Type} [Primcodable P] {r : P→Nat→Nat}
    (hr : Computable₂ r) :
    Computable (fun a : (Nat×P)×Term=>a.2.tyRen (liftRen r a.1)) :=
  termTypeStructuralComputable ((Primrec.succ.comp Primrec.fst).pair Primrec.snd).to_comp
    (tyRenGenericComputable hr) _ (termTyRenStep r)

theorem termTyRenPlainComputable {P : Type} [Primcodable P] {r : P→Nat→Nat}
    (hr : Computable₂ r) :
    Computable (fun a : P×Term=>a.2.tyRen (r a.1)) :=
  ((termTyRenComputable hr).comp (((Computable.const 0).pair Computable.fst).pair Computable.snd)).of_eq fun p=>by congr

def shiftTyTerm (n : Nat) (t : Term) := t.tyRen (·+n)
theorem shiftTyTermComputable : Computable₂ shiftTyTerm :=
  termTyRenPlainComputable (Primrec.nat_add.swap.to_comp)

theorem termTySubStep {P : Type} (r : P→Nat→Ty) (a : (Nat×P)×Term) :
    a.2.tySub (liftSub r a.1) =
      rebuildWithType (fun p=>p.2.sub (liftSub r p.1)) a
        ((termTypeDeps renBinder a).map (fun b=>b.2.tySub (liftSub r b.1))) := by
  rcases a with ⟨p,t⟩
  cases t <;> simp [Term.tySub,rebuildWithType,termTypeDeps,termFields,termSlot,liftSubUnder]

theorem termTySubComputable {P : Type} [Primcodable P] {r : P→Nat→Ty}
    (hr : Computable₂ r) :
    Computable (fun a : (Nat×P)×Term=>a.2.tySub (liftSub r a.1)) :=
  termTypeStructuralComputable ((Primrec.succ.comp Primrec.fst).pair Primrec.snd).to_comp
    (tySubGenericComputable hr) _ (termTySubStep r)

theorem termTySubPlainComputable {P : Type} [Primcodable P] {r : P→Nat→Ty}
    (hr : Computable₂ r) :
    Computable (fun a : P×Term=>a.2.tySub (r a.1)) := by
  have H := (termTySubComputable hr).comp (((Computable.const 0).pair Computable.fst).pair Computable.snd)
  refine H.of_eq fun p=>?_
  congr
  funext i
  simp [liftSub,show (fun x : Nat=>x+0)=id from rfl,Ty.ren_id]
  exact Ty.ren_id _

#print axioms termTyRenPlainComputable
#print axioms termTySubPlainComputable
end NativeLongAsk.OrderSemantic.ErasedSynthesis
