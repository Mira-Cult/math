import OrdinalAnalysisAdaptersOrbitPositions436.UniformPartial
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open Nat.Partrec.Code

def seedBranchNum {I:Index}(C:CoherentTags I)(i:Nat)(p:Nat×Nat):Nat:=
  if decide (seedDomain C i=1) then 0
  else if decide (seedDomain C i=2) then rawConsCode (limitValue C i (inputNat p)) 0 0
  else inputHigh p

/-- One recursive equation of the universal raw branch evaluator.
The only calls use the actual proper subterm fields; the high case
runs the actual finite iteration before its final call. -/
def codeStep {I:Index}(C:CoherentTags I)(c:MachineCode)(n:Nat)(p:Nat×Nat):Part Nat:=
  if decide (n=0) then Part.some 0
  else if !decide (rawRight n=0) then
    (branchCall c (rawRight n) p).map (fun y=>rawConsCode (rawTag n) (rawLeft n) y)
  else if decide (rawLeft n=0) then Part.some (seedBranchNum C (rawTag n) p)
  else
    let q:=domainNum C (rawLeft n)
    if decide (q=0) then Part.some 0
    else if decide (q=1) then
      (branchCall c (rawLeft n) (0,0)).map (fun y=>repeatCode (rawTag n) y (inputNat p+1))
    else if decide (q=2)||I.before (q-3) (rawTag n) then
      (branchCall c (rawLeft n) p).map (fun y=>rawConsCode (rawTag n) y 0)
    else
      (loopPartial I c (rawLeft n) (q-3) (inputNat p)).bind (fun x=>
        (branchCall c (rawLeft n) (1,x)).map (fun y=>rawConsCode (rawTag n) y 0))

abbrev StepArg:=MachineCode×Nat×Nat×Nat
def stepCode (p:StepArg):MachineCode:=p.1
def stepTerm (p:StepArg):Nat:=p.2.1
def stepInput (p:StepArg):Nat×Nat:=p.2.2

theorem codeStepPart {I:Index}(C:CoherentTags I)(U:UniformTags C)(R:RecursiveIndex I):
    Partrec (fun x:StepArg=>codeStep C (stepCode x) (stepTerm x) (stepInput x)):=by
  have hC:Computable stepCode:=Computable.fst
  have hT:Computable stepTerm:=Computable.fst.comp Computable.snd
  have hP:Computable stepInput:=Computable.snd.comp Computable.snd
  let i:StepArg→Nat:=fun x=>rawTag (stepTerm x)
  let a:StepArg→Nat:=fun x=>rawLeft (stepTerm x)
  let t:StepArg→Nat:=fun x=>rawRight (stepTerm x)
  let q:StepArg→Nat:=fun x=>domainNum C (a x)
  have hi:Computable i:=rawTagComp.comp hT
  have ha:Computable a:=rawLeftComp.comp hT
  have ht:Computable t:=rawRightComp.comp hT
  have hq:Computable q:=(domainNumComp C U R).comp ha
  have hn:=inputNatComp.comp hP
  have hhigh:=inputHighComp.comp hP
  have seed:Computable (fun x=>seedBranchNum C (i x) (stepInput x)):=by
    have hseed:=U.seedComp.comp hi
    exact (ifComp (boolEqComp hseed (Computable.const 1)) (Computable.const 0)
      (ifComp (boolEqComp hseed (Computable.const 2))
        (rawConsCodeComp (U.childrenComp.comp hi hn) (Computable.const 0) (Computable.const 0))
        hhigh)).of_eq (fun _=>rfl)
  have htail:Partrec (fun x:StepArg=>(branchCall (stepCode x) (t x) (stepInput x)).map (fun y=>rawConsCode (i x) (a x) y)):=
    (branchCallPart hC ht hP).map
      ((rawConsCodeComp (hi.comp Computable.fst) (ha.comp Computable.fst) Computable.snd).to₂)
  have hsucc:Partrec (fun x:StepArg=>(branchCall (stepCode x) (a x) (0,0)).map
      (fun y=>repeatCode (i x) y (inputNat (stepInput x)+1))):=
    (branchCallPart hC ha (Computable.const (0,0))).map
      ((repeatCodeJoint.comp ((hi.comp Computable.fst).pair
        (Computable.snd.pair (succComp.comp (hn.comp Computable.fst))))).to₂)
  have hkeep:Partrec (fun x:StepArg=>(branchCall (stepCode x) (a x) (stepInput x)).map (fun y=>rawConsCode (i x) y 0)):=
    (branchCallPart hC ha hP).map
      ((rawConsCodeComp (hi.comp Computable.fst) Computable.snd (Computable.const 0)).to₂)
  have hμ:=subComp hq (Computable.const 3)
  have hloop:=loopPartialPart I hC ha hμ hn
  have hlast:Partrec₂ (fun (x:StepArg) k=>(branchCall (stepCode x) (a x) (1,k)).map
      (fun y=>rawConsCode (i x) y 0)):=
    ((branchCallPart (hC.comp Computable.fst) (ha.comp Computable.fst)
      ((Computable.const 1).pair Computable.snd)).map
        ((rawConsCodeComp (hi.comp (Computable.fst.comp Computable.fst))
          Computable.snd (Computable.const 0)).to₂)).to₂
  have hcollapse:=hloop.bind hlast
  have hdispatch:Partrec (fun x:StepArg=>
      if decide (q x=0) then Part.some 0 else
      if decide (q x=1) then (branchCall (stepCode x) (a x) (0,0)).map
        (fun y=>repeatCode (i x) y (inputNat (stepInput x)+1))
      else if decide (q x=2)||I.before (q x-3) (i x) then
        (branchCall (stepCode x) (a x) (stepInput x)).map (fun y=>rawConsCode (i x) y 0)
      else (loopPartial I (stepCode x) (a x) (q x-3) (inputNat (stepInput x))).bind
        (fun k=>(branchCall (stepCode x) (a x) (1,k)).map (fun y=>rawConsCode (i x) y 0))):=
    partialIf (boolEqComp hq (Computable.const 0)) (Computable.const 0).partrec
      (partialIf (boolEqComp hq (Computable.const 1)) hsucc
        (partialIf (boolOrComp (boolEqComp hq (Computable.const 2)) (R.beforeComp.comp hμ hi))
          hkeep hcollapse))
  exact (partialIf (boolEqComp hT (Computable.const 0)) (Computable.const 0).partrec
    (partialIf (boolNotComp (boolEqComp ht (Computable.const 0))) htail
      (partialIf (boolEqComp ha (Computable.const 0)) seed.partrec hdispatch))).of_eq
    (fun _=>rfl)

def decodeStepInput (c:MachineCode)(n:Nat):StepArg:=
  (c,(Nat.unpair n).1,Nat.unpair (Nat.unpair n).2)
theorem decodeStepInputComp:Computable₂ decodeStepInput:=
  (Computable.fst.pair
    ((Computable.fst.comp (Computable.unpair.comp Computable.snd)).pair
      (Computable.unpair.comp (Computable.snd.comp (Computable.unpair.comp Computable.snd))))).to₂

def codeStepNat {I:Index}(C:CoherentTags I)(c:MachineCode)(n:Nat):Part Nat:=
  let x:=decodeStepInput c n
  codeStep C (stepCode x) (stepTerm x) (stepInput x)
theorem codeStepNatPart {I:Index}(C:CoherentTags I)(U:UniformTags C)(R:RecursiveIndex I):
    Partrec₂ (codeStepNat C):=(codeStepPart C U R).comp decodeStepInputComp

/-- Actual universal recursive program from Kleene's effective fixed
point theorem. Totality is proved separately by syntax induction. -/
theorem branchFixedCode {I:Index}(C:CoherentTags I)(U:UniformTags C)(R:RecursiveIndex I):
    ∃ c:MachineCode,∀ n p,branchCall c n p=codeStep C c n p:=by
  obtain ⟨c,hc⟩:=fixed_point₂ (codeStepNatPart C U R)
  refine ⟨c,fun n p=>?_⟩
  unfold branchCall
  rw [hc]
  simp [codeStepNat,decodeStepInput,stepCode,stepTerm,stepInput,Nat.unpair_pair]

#print axioms codeStepPart
#print axioms branchFixedCode
end NativeLongAsk.OrderSemantic.OrbitPosition
