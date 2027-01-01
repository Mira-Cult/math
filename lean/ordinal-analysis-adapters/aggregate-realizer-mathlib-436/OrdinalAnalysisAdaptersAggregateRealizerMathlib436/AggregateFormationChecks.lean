import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AggregateFormationCoding

/-! The exact finite formation premises and acceptance checker are
computed from their finite rule fields and the actual type operations. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk OrderFormation
open NativeQuery.NativeSyntaxPrimcodable
open scoped NativeQuery.NativeSyntaxPrimcodable

theorem boolEqPrim {A : Type} [Primcodable A] [BEq A] [LawfulBEq A] [DecidableEq A] :
    Primrec₂ (fun a b : A=>a==b) :=
  Primrec.eq.decide.of_eq fun a b=>by
    by_cases h:a=b <;> simp [h,beq_iff_eq]

theorem containsPrim {A : Type} [Primcodable A] [BEq A] [LawfulBEq A] [DecidableEq A] :
    Primrec₂ (fun xs : List A => fun a : A=>xs.contains a) :=
  (Primrec.list_any Primrec.fst (boolEqPrim.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).of_eq
    (fun p=>by exact @List.any_beq A _ p.1 p.2)


theorem listAllComputable {A B : Type} [Primcodable A] [Primcodable B]
    {f : A→List B} {p : A→B→Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable (fun a=>(f a).all (p a)) := by
  have H := FiniteBranchingFold.mapComputable f p hf hp
  have all : Primrec (fun l : List Bool=>l.all id) :=
    Primrec.list_all Primrec.id (Primrec.snd : Primrec (fun p : List Bool×Bool=>p.2))
  exact (all.to_comp.comp H).of_eq fun a=>by simp [List.all_map,Function.comp_def]

#print axioms listAllComputable

def premisesFields (s : Signature) (r : Shape) : List Signature :=
  let (tag,_,k,a,b):=ruleFields r
  let D:=s.kinds
  let C:=s.context
  let R:=s.result
  if tag=0 then [] else
    if tag=1 then [⟨D,a::C,b⟩] else
    if tag=2 then [⟨D,C,.arr a R⟩,⟨D,C,a⟩] else
    if tag=3 then [⟨k::D,C.map (fun a=>a.ren (·+1)),a⟩] else
    if tag=4 then [⟨D,C,.all k a⟩] else [⟨D,C,a⟩]

theorem premisesFieldsExact (s : Signature) (r : Shape) :
    premisesFields s r=premises s r := by cases r <;> rfl

theorem premisesComputable : Computable₂ premises := by
  let T := Signature×Shape
  have F := ruleFieldsPrim.comp (Primrec.snd : Primrec (fun x:T=>x.2))
  have ht := Primrec.fst.comp F
  have hk := (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp F
  have ha := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp F
  have hb := (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp F
  have hD := signatureKindsPrim.comp (Primrec.fst : Primrec (fun x:T=>x.1))
  have hC := signatureContextPrim.comp (Primrec.fst : Primrec (fun x:T=>x.1))
  have hR := signatureResultPrim.comp (Primrec.fst : Primrec (fun x:T=>x.1))
  have liftCtx : Computable (fun x:T=>x.1.context.map (fun a=>a.ren (·+1))) :=
    FiniteBranchingFold.mapComputable _ _ hC.to_comp
      (liftTyComputable.comp ((Computable.const 1).pair Computable.snd))
  have mk := mkSignaturePrim
  have mkL := mk.comp (hD.pair ((Primrec.list_cons.comp ha hC).pair hb))
  have mkA := mk.comp (hD.pair (hC.pair (arrPR.comp ha hR)))
  have mkB := mk.comp (hD.pair (hC.pair ha))
  have mkG := mk.to_comp.comp ((Primrec.list_cons.comp hk hD).to_comp.pair (liftCtx.pair ha.to_comp))
  have mkS := mk.comp (hD.pair (hC.pair (allPR.comp hk ha)))
  have H : Computable₂ premisesFields :=
    computableIte (Primrec.eq.comp ht (Primrec.const 0)).decide.to_comp (Computable.const [])
      (computableIte (Primrec.eq.comp ht (Primrec.const 1)).decide.to_comp (oneListPrim.to_comp.comp mkL.to_comp)
        (computableIte (Primrec.eq.comp ht (Primrec.const 2)).decide.to_comp (twoListPrim.to_comp.comp mkA.to_comp mkB.to_comp)
          (computableIte (Primrec.eq.comp ht (Primrec.const 3)).decide.to_comp (oneListPrim.to_comp.comp mkG)
            (computableIte (Primrec.eq.comp ht (Primrec.const 4)).decide.to_comp (oneListPrim.to_comp.comp mkS.to_comp)
              (oneListPrim.to_comp.comp mkB.to_comp)))))
  exact H.of_eq fun p=>premisesFieldsExact p.1 p.2

#print axioms premisesComputable

attribute [local irreducible] infer ruleFields fields premises reductions Ty.plug

theorem signatureOKComputable : Computable₂ signatureOK := by
  unfold signatureOK
  let T := Nat×Signature
  have g : Primrec (fun x:T=>x.1) := Primrec.fst
  have D := signatureKindsPrim.comp (Primrec.snd : Primrec (fun x:T=>x.2))
  have C := signatureContextPrim.comp (Primrec.snd : Primrec (fun x:T=>x.2))
  have R := signatureResultPrim.comp (Primrec.snd : Primrec (fun x:T=>x.2))
  have a := Primrec.list_all D (allowedPrim.comp (g.comp Primrec.fst) Primrec.snd).to₂
  have b : Computable (fun x:T=>x.2.context.all (fun t=>infer x.1 x.2.kinds t==some .star)) :=
    listAllComputable C.to_comp
      (boolEqPrim.to_comp.comp (inferComputable.comp
        ((g.comp Primrec.fst).to_comp.pair ((D.comp Primrec.fst).to_comp.pair Computable.snd)))
        (Computable.const (some Kind.star)))
  have c := boolEqPrim.to_comp.comp (inferComputable.comp (g.to_comp.pair (D.to_comp.pair R.to_comp)))
    (Computable.const (some Kind.star))
  exact Primrec.and.to_comp.comp (Primrec.and.to_comp.comp a.to_comp b) c

#print axioms signatureOKComputable

def localFields (g : Nat) (s : Signature) (r : Shape) : Bool :=
  let (tag,i,k,a,b):=ruleFields r
  if tag=0 then s.context[i]? == some s.result else
  if tag=1 then s.result == Ty.arr a b && infer g s.kinds a == some .star else
  if tag=2 then infer g s.kinds a == some .star else
  if tag=3 then s.result==Ty.all k a else
  if tag=4 then s.result==a.plug b && infer g s.kinds b==some k else
    a==s.result || (reductions a).contains s.result || (reductions s.result).contains a

theorem localFieldsExact (g : Nat) (s : Signature) (r : Shape) :
    localFields g s r=localCheck g s r := by cases r <;> simp [localFields,ruleFields,localCheck]

set_option maxHeartbeats 500000 in
theorem localCheckComputable : Computable (fun p : Nat×Signature×Shape=>localCheck p.1 p.2.1 p.2.2) := by
  let T := Nat×Signature×Shape
  have F := ruleFieldsPrim.comp (Primrec.snd.comp Primrec.snd : Primrec (fun x:T=>x.2.2))
  have ht := Primrec.fst.comp F
  have hi := (Primrec.fst.comp Primrec.snd).comp F
  have hk := (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp F
  have ha := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp F
  have hb := (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp F
  have hD := signatureKindsPrim.comp (Primrec.fst.comp Primrec.snd : Primrec (fun x:T=>x.2.1))
  have hC := signatureContextPrim.comp (Primrec.fst.comp Primrec.snd : Primrec (fun x:T=>x.2.1))
  have hR := signatureResultPrim.comp (Primrec.fst.comp Primrec.snd : Primrec (fun x:T=>x.2.1))
  have hI : Computable (fun x:T=>infer x.1 x.2.1.kinds (ruleFields x.2.2).2.2.2.1) :=
    inferComputable.comp (Computable.fst.pair (hD.to_comp.pair ha.to_comp))
  have hJ : Computable (fun x:T=>infer x.1 x.2.1.kinds (ruleFields x.2.2).2.2.2.2) :=
    inferComputable.comp (Computable.fst.pair (hD.to_comp.pair hb.to_comp))
  have star : Computable (fun x:T=>infer x.1 x.2.1.kinds (ruleFields x.2.2).2.2.2.1==some Kind.star) := boolEqPrim.to_comp.comp hI (Computable.const (some Kind.star))
  have HC : Computable (fun x:T=>x.2.1.context[(ruleFields x.2.2).2.1]? == some x.2.1.result) := boolEqPrim.to_comp.comp (Primrec.list_getElem?.comp hC hi).to_comp (Primrec.option_some.comp hR).to_comp
  have HL : Computable (fun x:T=>x.2.1.result==Ty.arr (ruleFields x.2.2).2.2.2.1 (ruleFields x.2.2).2.2.2.2 && infer x.1 x.2.1.kinds (ruleFields x.2.2).2.2.2.1==some Kind.star) := Primrec.and.to_comp.comp
    (boolEqPrim.comp hR (arrPR.comp ha hb)).to_comp star
  have HG : Computable (fun x:T=>x.2.1.result==Ty.all (ruleFields x.2.2).2.2.1 (ruleFields x.2.2).2.2.2.1) := (boolEqPrim.comp hR (allPR.comp hk ha)).to_comp
  have HS : Computable (fun x:T=>x.2.1.result==((ruleFields x.2.2).2.2.2.1).plug (ruleFields x.2.2).2.2.2.2 && infer x.1 x.2.1.kinds (ruleFields x.2.2).2.2.2.2==some (ruleFields x.2.2).2.2.1) := Primrec.and.to_comp.comp
    (boolEqPrim.to_comp.comp hR.to_comp (plugComputable.comp ha.to_comp hb.to_comp))
    (boolEqPrim.to_comp.comp hJ (Primrec.option_some.comp hk).to_comp)
  have HV : Computable (fun x:T=> (ruleFields x.2.2).2.2.2.1==x.2.1.result || (reductions (ruleFields x.2.2).2.2.2.1).contains x.2.1.result || (reductions x.2.1.result).contains (ruleFields x.2.2).2.2.2.1) := Primrec.or.to_comp.comp
    (Primrec.or.to_comp.comp (boolEqPrim.comp ha hR).to_comp
      (containsPrim.to_comp.comp (reductionsComputable.comp ha.to_comp) hR.to_comp))
    (containsPrim.to_comp.comp (reductionsComputable.comp hR.to_comp) ha.to_comp)
  have H : Computable (fun p:T=>localFields p.1 p.2.1 p.2.2) :=
    computableIte (Primrec.eq.comp ht (Primrec.const 0)).decide.to_comp HC
    (computableIte (Primrec.eq.comp ht (Primrec.const 1)).decide.to_comp HL
      (computableIte (Primrec.eq.comp ht (Primrec.const 2)).decide.to_comp star
        (computableIte (Primrec.eq.comp ht (Primrec.const 3)).decide.to_comp HG
          (computableIte (Primrec.eq.comp ht (Primrec.const 4)).decide.to_comp HS HV))))
  exact H.of_eq fun p=>localFieldsExact p.1 p.2.1 p.2.2

theorem ruleCheckComputable : Computable (fun p : Nat×Signature×Shape=>ruleCheck p.1 p.2.1 p.2.2) := by
  unfold ruleCheck
  exact Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp (signatureOKComputable.comp Computable.fst (Computable.fst.comp Computable.snd))
      (listAllComputable (premisesComputable.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))
        (signatureOKComputable.comp (Computable.fst.comp Computable.fst) Computable.snd)))
    localCheckComputable

#print axioms ruleCheckComputable
end NativeLongAsk.OrderSemantic.ErasedSynthesis
