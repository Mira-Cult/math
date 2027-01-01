import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AggregatePotentialTypeComputability

/-! Exact native term field decoding and general recursive
capture-safe variable renaming from a computable numerical map.
Typing and formation enumeration do not participate in this operation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk NativeLongAsk.ReceiptProofPlan.Numeric
open NativeQuery.NativeSyntaxPrimcodable NativeQuery.NativeSyntaxNumbers
open Aperture.Bridge Aperture.Code
open scoped NativeQuery.NativeSyntaxPrimcodable

abbrev TermFields := Nat×Nat×Kind×Ty×Term×Term

def termFields : Term→TermFields
  | .var i=>(0,i,.star,.var 0,.var 0,.var 0)
  | .lam a b=>(1,0,.star,a,.var 0,b)
  | .app a b=>(2,0,.star,.var 0,a,b)
  | .gen k b=>(3,0,k,.var 0,.var 0,b)
  | .spec a t=>(4,0,.star,t,a,.var 0)
  | .ask a=>(5,0,.star,.var 0,a,.var 0)

def decodeTerm (n : Nat) : Term := (Encodable.decode n).getD (.var 0)
theorem decodeTermPrim : Primrec decodeTerm :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const (Term.var 0))
theorem decodeTermExact (a : Term) : decodeTerm (termCode a)=a := by
  unfold decodeTerm
  change (Encodable.decode (Encodable.encode a)).getD _=a
  simp

def rawTermFields (n : Nat) : TermFields :=
  let t:=rawTag n
  (t,if t=0 then leftNat n/2 else 0,
    if t=3 then decodeKind (leftNat n) else .star,
    if t=1 then decodeTy (leftNat n) else if t=4 then decodeTy (rightNat n) else .var 0,
    if t=2∨t=4∨t=5 then decodeTerm (leftNat n) else .var 0,
    if t=1∨t=2∨t=3 then decodeTerm (rightNat n) else .var 0)

theorem rawTermFieldsExact (a : Term) : rawTermFields (termCode a)=termFields a := by
  unfold rawTermFields
  rw [rawTag_exact]
  cases a <;> simp [termFields,termTag,decodeTyExact,decodeKindExact,decodeTermExact]

theorem rawTermFieldsPrim : Primrec rawTermFields := by
  unfold rawTermFields
  exact tagPrim.pair
    ((Primrec.ite (Primrec.eq.comp tagPrim (Primrec.const 0))
      (Primrec.nat_div.comp leftPrim (Primrec.const 2)) (Primrec.const 0)).pair
    ((Primrec.ite (Primrec.eq.comp tagPrim (Primrec.const 3))
      (decodeKindPrim.comp leftPrim) (Primrec.const Kind.star)).pair
    ((Primrec.ite (Primrec.eq.comp tagPrim (Primrec.const 1)) (decodeTyPrim.comp leftPrim)
      (Primrec.ite (Primrec.eq.comp tagPrim (Primrec.const 4)) (decodeTyPrim.comp rightPrim) (Primrec.const (Ty.var 0)))).pair
    ((Primrec.ite ((Primrec.eq.comp tagPrim (Primrec.const 2)).or ((Primrec.eq.comp tagPrim (Primrec.const 4)).or (Primrec.eq.comp tagPrim (Primrec.const 5))))
      (decodeTermPrim.comp leftPrim) (Primrec.const (Term.var 0))).pair
    (Primrec.ite ((Primrec.eq.comp tagPrim (Primrec.const 1)).or ((Primrec.eq.comp tagPrim (Primrec.const 2)).or (Primrec.eq.comp tagPrim (Primrec.const 3))))
      (decodeTermPrim.comp rightPrim) (Primrec.const (Term.var 0)))))))

theorem termFieldsPrim : Primrec termFields :=
  (rawTermFieldsPrim.comp Primrec.encode).of_eq rawTermFieldsExact

theorem termCodePrim : Primrec termCode := Primrec.encode
theorem termCodePos (t : Term) : termCode t>0 := by
  apply Nat.pos_of_ne_zero
  cases t with
  | var i=>rw [termCode_var];exact rawVar_ne_zero i
  | lam a b=>rw [termCode_lam];exact rawBin_ne_zero (tyCode a) (termCode b) 1
  | app a b=>rw [termCode_app];exact rawBin_ne_zero (termCode a) (termCode b) 2
  | gen k b=>rw [termCode_gen];exact rawBin_ne_zero (kindCode k) (termCode b) 3
  | spec a b=>rw [termCode_spec];exact rawBin_ne_zero (termCode a) (tyCode b) 4
  | ask a=>rw [termCode_ask];exact fork_ne_zero (termCode a) 10

theorem termChildCodesLt (a : Term) :
    (termTag a=2∨termTag a=4∨termTag a=5→termCode (termFields a).2.2.2.2.1<termCode a) ∧
    (termTag a=1∨termTag a=2∨termTag a=3→termCode (termFields a).2.2.2.2.2<termCode a) := by
  have H:=child_lt (termCode a) (Nat.ne_of_gt (termCodePos a))
  constructor
  · intro h
    cases a <;> simp [termFields,termTag] at h ⊢ <;> simpa using H.1
  · intro h
    cases a <;> simp [termFields,termTag] at h ⊢ <;> simpa using H.2

theorem termAskPrim : Primrec Term.ask :=
  Primrec.encode_iff.mp ((unNodePR.comp (Primrec.const 5) Primrec.encode).of_eq fun a=>by
    change unNode 5 (termCode a)=termCode (.ask a)
    unfold unNode atom fork
    rw [termCode_ask,atomPR_correct])

def termDeps {P : Type} (binder : P→P) (x : P×Term) : List (P×Term) :=
  let (tag,_,_,_,a,b):=termFields x.2
  if tag=0 then [] else
    if tag=1 then [(binder x.1,b)] else
    if tag=2 then [(x.1,a),(x.1,b)] else
    if tag=3 then [(x.1,b)] else [(x.1,a)]

theorem termDepsDecrease {P : Type} (binder : P→P) (x y : P×Term)
    (h : y∈termDeps binder x) : termCode y.2 < termCode x.2 := by
  rcases x with ⟨c,t⟩
  have H:=termChildCodesLt t
  cases t <;> simp [termDeps,termFields,termTag] at h H ⊢
  all_goals rcases h with rfl|rfl <;> tauto

theorem termDepsComputable {P : Type} [Primcodable P] {binder : P→P}
    (h : Computable binder) : Computable (termDeps binder) := by
  let F := termFieldsPrim.comp (Primrec.snd : Primrec (fun x : P×Term=>x.2))
  have ht := Primrec.fst.comp F
  have ha := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).comp F
  have hb := (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).comp F
  exact computableIte (Primrec.eq.comp ht (Primrec.const 0)).decide.to_comp (Computable.const [])
    (computableIte (Primrec.eq.comp ht (Primrec.const 1)).decide.to_comp
      (oneListPrim.to_comp.comp ((h.comp Computable.fst).pair hb.to_comp))
      (computableIte (Primrec.eq.comp ht (Primrec.const 2)).decide.to_comp
        (twoListPrim.to_comp.comp (Computable.fst.pair ha.to_comp) (Computable.fst.pair hb.to_comp))
        (computableIte (Primrec.eq.comp ht (Primrec.const 3)).decide.to_comp
          (oneListPrim.to_comp.comp (Computable.fst.pair hb.to_comp))
          (oneListPrim.to_comp.comp (Computable.fst.pair ha.to_comp)))))

theorem termStructuralComputable {P B : Type} [Primcodable P] [Primcodable B]
    {binder : P→P} (hb : Computable binder) (base : B)
    (join : (P×Term)→List B→B) (hj : Computable₂ join) (f : P×Term→B)
    (step : ∀ a,f a=join a ((termDeps binder a).map f)) : Computable f :=
  FiniteBranchingFold.structuralComputable (termDeps binder) (fun _=>base) join
    (termDepsComputable hb) (Computable.const base) hj (fun a=>termCode a.2)
    (termCodePrim.to_comp.comp Computable.snd) f (termDepsDecrease binder) step

def termSlot (xs : List Term) (n : Nat) : Term := (xs[n]?).getD (.var 0)
theorem termSlotPrim : Primrec₂ termSlot :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd) (Primrec.const _)

def rebuildTerm {P : Type} (v : P→Nat→Term) (a : P×Term) (xs : List Term) : Term :=
  let (tag,i,k,t,_,_):=termFields a.2
  let x:=termSlot xs 0
  let y:=termSlot xs 1
  if tag=0 then v a.1 i else
    if tag=1 then .lam t x else
    if tag=2 then .app x y else
    if tag=3 then .gen k x else
    if tag=4 then .spec x t else .ask x

theorem rebuildTermComputable {P : Type} [Primcodable P] {v : P→Nat→Term}
    (hv : Computable₂ v) : Computable₂ (rebuildTerm v) := by
  let T := (P×Term)×List Term
  let F := termFieldsPrim.comp (Primrec.snd.comp Primrec.fst : Primrec (fun p:T=>p.1.2))
  have ht := Primrec.fst.comp F
  have hi := (Primrec.fst.comp Primrec.snd).comp F
  have hk := (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp F
  have ha := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp F
  have hx : Primrec (fun p:T=>termSlot p.2 0) := termSlotPrim.comp Primrec.snd (Primrec.const 0)
  have hy : Primrec (fun p:T=>termSlot p.2 1) := termSlotPrim.comp Primrec.snd (Primrec.const 1)
  exact computableIte (Primrec.eq.comp ht (Primrec.const 0)).decide.to_comp
    (hv.comp (Computable.fst.comp Computable.fst) hi.to_comp)
    (computableIte (Primrec.eq.comp ht (Primrec.const 1)).decide.to_comp (termLamPR.to_comp.comp ha.to_comp hx.to_comp)
      (computableIte (Primrec.eq.comp ht (Primrec.const 2)).decide.to_comp (termAppPR.to_comp.comp hx.to_comp hy.to_comp)
        (computableIte (Primrec.eq.comp ht (Primrec.const 3)).decide.to_comp (termGenPR.to_comp.comp hk.to_comp hx.to_comp)
          (computableIte (Primrec.eq.comp ht (Primrec.const 4)).decide.to_comp (termSpecPR.to_comp.comp hx.to_comp ha.to_comp)
            (termAskPrim.to_comp.comp hx.to_comp)))))

def liftRen {P : Type} (r : P→Nat→Nat) (p : Nat×P) (i : Nat) : Nat :=
  if i<p.1 then i else r p.2 (i-p.1)+p.1

def renBinder {P : Type} (p : Nat×P) : Nat×P := (p.1+1,p.2)

theorem liftRenUnder {P : Type} (r : P→Nat→Nat) (p : Nat×P) :
    upRen (liftRen r p)=liftRen r (renBinder p) := by
  funext i
  cases i with
  | zero=>simp [upRen,liftRen,renBinder]
  | succ i=>
    unfold upRen liftRen renBinder
    simp only [Nat.succ_lt_succ_iff,Nat.succ_sub_succ_eq_sub]
    split <;> omega

theorem liftRenComputable {P : Type} [Primcodable P] {r : P→Nat→Nat}
    (hr : Computable₂ r) : Computable₂ (liftRen r) := by
  unfold liftRen
  exact computableIte (Primrec.nat_lt.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).decide.to_comp
    Computable.snd
    (Primrec.nat_add.to_comp.comp
      (hr.comp (Computable.snd.comp Computable.fst)
        (Primrec.nat_sub.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).to_comp)
      (Computable.fst.comp Computable.fst))

theorem renTermStep {P : Type} (r : P→Nat→Nat) (a : (Nat×P)×Term) :
    a.2.ren (liftRen r a.1) =
      rebuildTerm (fun p i=>Term.var (liftRen r p i)) a
        ((termDeps renBinder a).map (fun b=>b.2.ren (liftRen r b.1))) := by
  rcases a with ⟨p,t⟩
  cases t <;> simp [Term.ren,rebuildTerm,termDeps,termFields,termSlot,liftRenUnder]

theorem renTermComputable {P : Type} [Primcodable P] {r : P→Nat→Nat}
    (hr : Computable₂ r) :
    Computable (fun a : (Nat×P)×Term=>a.2.ren (liftRen r a.1)) :=
  termStructuralComputable ((Primrec.succ.comp Primrec.fst).pair Primrec.snd).to_comp (.var 0)
    (rebuildTerm (fun p i=>Term.var (liftRen r p i)))
    (rebuildTermComputable (termVarPR.to_comp.comp (liftRenComputable hr))) _ (renTermStep r)

theorem renPlainComputable {P : Type} [Primcodable P] {r : P→Nat→Nat}
    (hr : Computable₂ r) : Computable (fun a : P×Term=>a.2.ren (r a.1)) :=
  ((renTermComputable hr).comp (((Computable.const 0).pair Computable.fst).pair Computable.snd)).of_eq fun p=>by congr

#print axioms termFieldsPrim
#print axioms renPlainComputable
end NativeLongAsk.OrderSemantic.ErasedSynthesis
