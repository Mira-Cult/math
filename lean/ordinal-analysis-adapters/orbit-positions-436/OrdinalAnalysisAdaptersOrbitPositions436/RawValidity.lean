import OrdinalAnalysisAdaptersOrbitPositions436.RawGeneratorNumeric
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code uncode code_uncode uncode_code code_arg_lt code_tail_lt pair_strict)
open Aperture.Batch (decoded encoded)
open Aperture.Bridge Aperture.Code

def headNum (f:Nat→Nat→Bool)(i a b:Nat):Bool:=
  if b=0 then true else
    f (rawTag b) i||(decide (rawTag b=i)&&!rawBeforeNum f a (rawLeft b))

def legalStep (v:Nat→Bool)(f:Nat→Nat→Bool)(n:Nat)(l:List Bool):Bool:=
  if n=0 then true else
    v (rawTag n)&&prev false n l (rawLeft n)&&prev false n l (rawRight n)&&
      scanAll (rawBeforeNum f) (rawLeft n) (generatorsNum f (rawTag n) (rawLeft n))
        (generatorsNum f (rawTag n) (rawLeft n)).length&&
      headNum f (rawTag n) (rawLeft n) (rawRight n)

def legalNum (v:Nat→Bool)(f:Nat→Nat→Bool):Nat→Bool:=tableAt (legalStep v f)

theorem headNumComp {f:Nat→Nat→Bool}(hf:Computable₂ f):
    Computable (fun p:Nat×Nat×Nat=>headNum f p.1 p.2.1 p.2.2):=by
  let j:=rawTagComp.comp (Computable.snd.comp Computable.snd : Computable (fun p:Nat×Nat×Nat=>p.2.2))
  apply (ifComp (boolEqComp (Computable.snd.comp Computable.snd) (Computable.const 0)) (Computable.const true)
    (boolOrComp (hf.comp j Computable.fst)
      (boolAndComp (boolEqComp j Computable.fst)
        (boolNotComp ((rawBeforeNumComp hf).comp (Computable.fst.comp Computable.snd)
          (rawLeftComp.comp (Computable.snd.comp Computable.snd))))))).of_eq
  intro p;by_cases h:p.2.2=0 <;>simp [headNum,h,j]

theorem legalStepComp {v:Nat→Bool}{f:Nat→Nat→Bool}(hv:Computable v)(hf:Computable₂ f):
    Computable₂ (legalStep v f):=by
  have hi:=rawTagComp.comp (Computable.fst : Computable (fun p:Nat×List Bool=>p.1))
  have ha:=rawLeftComp.comp (Computable.fst : Computable (fun p:Nat×List Bool=>p.1))
  have hb:=rawRightComp.comp (Computable.fst : Computable (fun p:Nat×List Bool=>p.1))
  have hg:=(generatorsNumComp hf).comp hi ha
  exact (ifComp (boolEqComp Computable.fst (Computable.const 0)) (Computable.const true)
    (boolAndComp
      (boolAndComp (boolAndComp (boolAndComp (hv.comp hi) (prevComp false Computable.fst Computable.snd ha))
        (prevComp false Computable.fst Computable.snd hb))
        ((scanAllComp (rawBeforeNumComp hf)).comp ha hg))
      ((headNumComp hf).comp (hi.pair (ha.pair hb))))).to₂.of_eq
    (fun p=>by rcases p with ⟨n,l⟩;by_cases h:n=0 <;>simp [legalStep,h])

theorem legalNumComp {v:Nat→Bool}{f:Nat→Nat→Bool}(hv:Computable v)(hf:Computable₂ f):
    Computable (legalNum v f):=tableAtComp (legalStepComp hv hf)

theorem headNumExact (I:Index)(i:Nat)(a b:RawTerm):
    headNum I.before i (code a) (code b)=headOK I i a b:=by
  cases b with
  | zero=>rfl
  | cons j b t=>simp [headNum,headOK,show code (.cons j b t)≠0 from by simp [ParameterFreeReaders.Buchholz.code],
      rawTagCode,rawLeftCode,rawBeforeNumExact]

theorem legalNumExact (I:Index)(t:RawTerm):legalNum I.valid I.before (code t)=rawLegal I t:=by
  induction t with
  | zero=>rfl
  | cons i a b ia ib=>
    unfold legalNum tableAt legalStep
    simp only [show code (.cons i a b)≠0 from by simp [ParameterFreeReaders.Buchholz.code],
      ite_false,rawTagCode,rawLeftCode,rawRightCode]
    rw [prevTable _ _ _ _ (code_arg_lt ..),prevTable _ _ _ _ (code_tail_lt ..)]
    change (I.valid i&&legalNum I.valid I.before (code a)&&legalNum I.valid I.before (code b)&&
      scanAll (rawBeforeNum I.before) (code a) (generatorsNum I.before i (code a)) _&&
      headNum I.before i (code a) (code b))=_
    rw [ia,ib,scanAllList,generatorsNumExact,headNumExact]
    simp [rawLegal,List.all_map,Function.comp_def,rawBeforeNumExact]

theorem collapseRecursive {I:Index}(h:RecursiveIndex I):RecursiveIndex (collapseIndex I):=by
  constructor
  · have hlegal:Computable (fun n=>rawLegal I (uncode n)):=
      (legalNumComp h.validComp h.beforeComp).of_eq (fun n=>by rw [←code_uncode n,legalNumExact,uncode_code])
    have hc:Computable (fun n=>countable I (uncode n)):=by
      apply (ifComp (boolEqComp Computable.id (Computable.const 0)) (Computable.const true)
        (boolEqComp rawTagComp (Computable.const I.bottom))).of_eq
      intro n
      rw [←code_uncode n,uncode_code]
      cases t:uncode n with
      | zero=>rfl
      | cons j a b=>
        change (if code (.cons j a b)=0 then true else decide (rawTag (code (.cons j a b))=I.bottom))=_
        have hn:code (.cons j a b)≠0:=Nat.succ_ne_zero _
        rw [ite_eq_right hn,rawTagCode]
        rfl
    exact (ifComp (boolEqComp Computable.id (Computable.const 0)) (Computable.const true)
      (boolAndComp (hlegal.comp predComp) (hc.comp predComp))).of_eq
      (fun n=>by by_cases q:n=0 <;>simp [collapseIndex,q])
  · have hc:Computable₂ (fun a b=>rawBefore I (uncode a) (uncode b)):=
      (rawBeforeNumComp h.beforeComp).of_eq (fun p=>rawBeforeNumExactAll I p.1 p.2)
    exact (ifComp (boolEqComp Computable.fst (Computable.const 0)) (Computable.const false)
      (ifComp (boolEqComp Computable.snd (Computable.const 0)) (Computable.const true)
        (hc.comp (predComp.comp Computable.fst) (predComp.comp Computable.snd)))).to₂.of_eq
      (fun p=>by rcases p with ⟨a,b⟩;by_cases q:a=0 <;>by_cases r:b=0 <;>simp [collapseIndex,q,r])

#print axioms collapseRecursive
end NativeLongAsk.OrderSemantic.OrbitPosition
