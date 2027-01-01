import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AggregateJoinComputability
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AggregateFormationCoding

/-! Computability of each exact independent one-rule candidate,
using already-computed premise terms. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk OrderPotential OrderFormation OrdinalAnalysis
open NativeQuery.NativeSyntaxPrimcodable
open scoped NativeQuery.NativeSyntaxPrimcodable

theorem moveDictionaryPrim : Primrec₂ moveDictionary := by
  unfold moveDictionary
  exact Primrec.ite (Primrec.nat_lt.comp Primrec.snd Primrec.fst) (Primrec.succ.comp Primrec.snd)
    (Primrec.ite (Primrec.eq.comp Primrec.snd Primrec.fst) (Primrec.const 0) Primrec.snd)

def moveTerm (n : Nat) (t : Term) := t.ren (moveDictionary n)
theorem moveTermComputable : Computable₂ moveTerm :=
  renPlainComputable moveDictionaryPrim.to_comp

def optSlot (xs : List (Option Term)) (n : Nat) : Option Term := (xs[n]?).getD none
theorem optSlotPrim : Primrec₂ optSlot :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd) (Primrec.const none)

def assembleFields (p : Signature×Shape×Term×Term) : Term :=
  let (s,r,x,y):=p
  let (tag,i,k,a,b):=ruleFields r
  if tag=0 then .var i else
    if tag=1 then .lam (potential a) x else
    if tag=2 then .app x y else
    if tag=3 then .gen k (.lam (dict k (.var 0)) (moveTerm s.context.length x)) else
    if tag=4 then .app (.spec x (potential b)) (inContext s (joinTerm b)) else x

def candidateFields (p : Signature×Shape×List (Option Term)) : Option Term :=
  let (s,r,slots):=p
  let tag:=(ruleFields r).1
  let u:=optSlot slots 0
  let v:=optSlot slots 1
  let t:=assembleFields (s,r,u.getD (.var 0),v.getD (.var 0))
  if tag=0 then some t else
    if tag=2 then (if u.isSome && v.isSome then some t else none) else
      if u.isSome then some t else none

theorem candidateFieldsExact (p : Signature×Shape×List (Option Term)) :
    candidateFields p=candidate p.1 p.2.1 p.2.2 := by
  rcases p with ⟨s,r,xs⟩
  cases r <;> simp only [candidateFields,assembleFields,ruleFields,candidate,Aggregate.collect,premises,
    List.length_nil,List.length_cons,reduceCtorEq,↓reduceIte]
  · rfl
  all_goals
    simp only [optSlot]
    cases h0 : (xs[0]?).getD none <;> cases h1 : (xs[1]?).getD none <;>
      simp [h0,h1,assemblePotential,moveTerm]
  rfl

attribute [local irreducible] ruleFields potential dict moveTerm inContext joinTerm

theorem assembleFieldsComputable : Computable assembleFields := by
  let T := Signature×Shape×Term×Term
  have F := ruleFieldsPrim.comp (Primrec.fst.comp Primrec.snd : Primrec (fun x:T=>x.2.1))
  have ht := Primrec.fst.comp F
  have hi := (Primrec.fst.comp Primrec.snd).comp F
  have hk := (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp F
  have ha := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp F
  have hb := (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp F
  have hx : Primrec (fun p:T=>p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hy : Primrec (fun p:T=>p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hlen : Primrec (fun p:T=>p.1.context.length) :=
    Primrec.list_length.comp (signatureContextPrim.comp Primrec.fst)
  have gen := genC hk.to_comp (lamC (dictComputable.comp hk.to_comp (Computable.const (Ty.var 0)))
    (moveTermComputable.comp hlen.to_comp hx.to_comp))
  have spec := appC (specC hx.to_comp (potentialComputable.comp hb.to_comp))
    (inContextComputable.comp Computable.fst (joinTermComputable.comp hb.to_comp))
  exact computableIte (Primrec.eq.comp ht (Primrec.const 0)).decide.to_comp (termVarPR.to_comp.comp hi.to_comp)
    (computableIte (Primrec.eq.comp ht (Primrec.const 1)).decide.to_comp (lamC (potentialComputable.comp ha.to_comp) hx.to_comp)
      (computableIte (Primrec.eq.comp ht (Primrec.const 2)).decide.to_comp (appC hx.to_comp hy.to_comp)
        (computableIte (Primrec.eq.comp ht (Primrec.const 3)).decide.to_comp gen
          (computableIte (Primrec.eq.comp ht (Primrec.const 4)).decide.to_comp spec hx.to_comp))))

theorem candidateFieldsComputable : Computable candidateFields := by
  let T := Signature×Shape×List (Option Term)
  have ht := Primrec.fst.comp (ruleFieldsPrim.comp (Primrec.fst.comp Primrec.snd : Primrec (fun x:T=>x.2.1)))
  have hu : Primrec (fun x:T=>optSlot x.2.2 0) := optSlotPrim.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)
  have hv : Primrec (fun x:T=>optSlot x.2.2 1) := optSlotPrim.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)
  have hx := Primrec.option_getD.comp hu (Primrec.const (Term.var 0))
  have hy := Primrec.option_getD.comp hv (Primrec.const (Term.var 0))
  have t : Computable (fun p:T=>some (assembleFields (p.1,p.2.1,(optSlot p.2.2 0).getD (.var 0),(optSlot p.2.2 1).getD (.var 0)))) :=
    Primrec.option_some.to_comp.comp (assembleFieldsComputable.comp
      (Computable.fst.pair ((Computable.fst.comp Computable.snd).pair (hx.to_comp.pair hy.to_comp))))
  have u := Primrec.option_isSome.comp hu
  have v := Primrec.option_isSome.comp hv
  have H : Computable (fun p:T=>bif (optSlot p.2.2 0).isSome && (optSlot p.2.2 1).isSome then (some (assembleFields (p.1,p.2.1,(optSlot p.2.2 0).getD (.var 0),(optSlot p.2.2 1).getD (.var 0)))) else none) :=
    Computable.cond (Primrec.and.comp u v).to_comp t (Computable.const none)
  have J := Computable.cond u.to_comp t (Computable.const none)
  exact computableIte (Primrec.eq.comp ht (Primrec.const 0)).decide.to_comp t
    (computableIte (Primrec.eq.comp ht (Primrec.const 2)).decide.to_comp
      (H.of_eq fun p=>by simp [Bool.cond_eq_ite]) (J.of_eq fun p=>by simp [Bool.cond_eq_ite]))

theorem candidateComputable : Computable (fun p : Signature×Shape×List (Option Term)=>candidate p.1 p.2.1 p.2.2) :=
  candidateFieldsComputable.of_eq candidateFieldsExact

#print axioms candidateComputable
end NativeLongAsk.OrderSemantic.ErasedSynthesis
