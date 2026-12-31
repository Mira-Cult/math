import NativeQueryComputability.NumericalAssembly
import ArithmeticCodingMathlib.SerializedComparator
import NativeSourceReceiptExact


/-! Exact generator of the dynamically comparator-dependent numerical
helper in the native chronological cache. -/
namespace NativeQuery.FailureSerial
open Aperture.Bridge Aperture.Code Aperture.Graded.PrimitiveDescent.Index
open Aperture.ComputabilityBridge.SerializedComparator Aperture.ComputabilityBridge
open NativeQuery.NativeChronologicalOracle
attribute [local irreducible] serial Aperture.Code.first Aperture.Code.constant prefixLast chooseS eqS twoS oneS pv
set_option maxHeartbeats 50000

def failureWith (firstCode lastCode oneCode zeroCode p : Nat) : Nat :=
  chooseS (oneS firstCode (pv 1)) zeroCode
    (eqS (twoS p (pv 0) (oneS lastCode (pv 1))) oneCode zeroCode oneCode)

theorem failureWithPR (firstCode lastCode oneCode zeroCode : Nat) : Primrec (failureWith firstCode lastCode oneCode zeroCode) :=
  chooseSPR.comp (Primrec.pair (Primrec.const (oneS firstCode (pv 1))) (Primrec.pair (Primrec.const zeroCode)
    (eqSPR.comp (Primrec.pair (twoSPR.comp (Primrec.pair Primrec.id (Primrec.const (pv 0,oneS lastCode (pv 1))))) (Primrec.const (oneCode,zeroCode,oneCode))))))
def serialFailure (p : Nat) : Nat := failureWith (serial first) (serial prefixLast) (conS 1) z p
theorem serialFailurePR : Primrec serialFailure := failureWithPR _ _ _ _

theorem serialFailureExact (p : PR 2) : serialFailure (serial p)=serial (NativeQuery.NativeChronologicalOracle.failure p) := by
  unfold serialFailure failureWith NativeQuery.NativeChronologicalOracle.failure
  have e : conS 1=serial (constant (n:=2) 1) := (constantSerial (n:=2) 1).symm
  rw [pv0,pv1,z2,e,oneSExact,oneSExact,twoSExact,eqSExact,chooseSExact]

#print axioms serialFailurePR
#print axioms serialFailureExact
end NativeQuery.FailureSerial


/-! Exact recursive chronological launch from a raw CPS term and
serialized numerical comparator. This is the complete native assembly
backend; extracting the CPS instruction list from a Stock certificate
is a separate frontend. -/
namespace NativeQuery.NativeLaunchAssemblyMachine
open Aperture.Bridge Aperture.Graded.PrimitiveDescent.Index
open NativeLongAsk (Term Ty CN)
open NativeQuery.NativeSyntaxPrimcodable NativeQuery.NativeRawChurchBuilders NativeQuery.NativeRawChurchComputable
open NativeQuery.NativeRawChronological NativeQuery.NativeRawPRCompiler NativeQuery.NativeChronologicalOracle
open NativeQuery.NativeTypedBuilders NativeQuery.NativeChurchBuilders NativeQuery.AddressedTypeTranslation
open NativeQuery.NativeRawShifts NativeQuery.RawPRMachineKernels NativeQuery.FailureSerial
open Encodable Nat.Partrec.Code
open scoped NativeQuery.NativeSyntaxPrimcodable
set_option maxRecDepth 5000
set_option maxHeartbeats 150000
attribute [local irreducible] serial prefixAppend prefixLookup missing failedIndex NativeQuery.NativeChronologicalOracle.failure compileRaw

variable {A : Type} [Primcodable A]
private theorem lc {a : A→Ty} {t : A→Term} (ha : Computable a) (ht : Computable t) :
    Computable (fun x=>Term.lam (a x) (t x)) := termLamPR.to_comp.comp ha ht
private theorem ac {f t : A→Term} (hf : Computable f) (ht : Computable t) :
    Computable (fun x=>Term.app (f x) (t x)) := termAppPR.to_comp.comp hf ht
private theorem tc (a : Ty) : Computable (fun _ : A=>a) := Computable.const a
private theorem kc (t : Term) : Computable (fun _ : A=>t) := Computable.const t
private theorem askPrim : Primrec Term.ask :=
  Primrec.encode_iff.mp ((NativeQuery.NativeSyntaxNumbers.forkPRProof.comp Primrec.encode (Primrec.const 10)).of_eq
    fun t=>(NativeLongAsk.termCode_ask t).symm)

def stepBuild (test : Term) : Term :=
  let Y := v 0; let k := v 1; let s := v 2
  let success := Term.app (.app k (NativeLongAsk.numeral 0)) (binaryRaw prefixAppend Y s)
  let bad := unaryRaw failedIndex s
  .lam CN (.lam (C CN) (.ask (.lam CN (ifZeroRaw test success bad))))

theorem stepBuildComp : Computable stepBuild := by
  have hi : Computable (fun test : Term=>ifZeroRaw test
      (.app (.app (v 1) (NativeLongAsk.numeral 0)) (binaryRaw prefixAppend (v 0) (v 2)))
      (unaryRaw failedIndex (v 2))) := by
    exact ac (iterComp (tc (.arr CN CN)) Computable.id (kc _) (kc _)) (kc (NativeLongAsk.numeral 0))
  exact lc (tc CN) (lc (tc (C CN)) (askPrim.to_comp.comp (lc (tc CN) hi)))

def fillBuild (one count : Term) : Term :=
  let s := v 1; let k := v 0
  let A := M CN
  let step := Term.lam A (bindRaw CN CN (v 0) (.lam CN one))
  let m := iterRaw A count step (etaRaw CN (NativeLongAsk.numeral 0))
  .lam CN (.lam (C CN) (.app (.app m s) k))

theorem fillBuildComp : Computable₂ fillBuild := by
  let cn := tc (A:=Term×Term) CN
  have h := bindComp cn cn (kc (v 0)) (lc cn (Computable.fst : Computable (Prod.fst : Term×Term→Term)))
  have hm := iterComp (tc (M CN)) Computable.snd (lc (tc (M CN)) h) (kc (etaRaw CN (NativeLongAsk.numeral 0)))
  exact lc cn (lc (tc (C CN)) (ac (ac hm (kc (v 1))) (kc (v 0))))

def oracleBuild (f : Term) : Term :=
  let k := v 0; let s := v 1; let i := v 3
  let read := Term.lam CN (.lam CN (.lam (C CN) (.app (.app k (binaryRaw prefixLookup i s)) s)))
  .lam CN (bindRaw CN CN f read)

theorem oracleBuildComp : Computable oracleBuild :=
  lc (tc CN) (bindComp (tc CN) (tc CN) Computable.id (kc _))

def finalBuild (f : Term) : Term :=
  .lam CN (.lam CN (.app (.app f (v 0)) (.lam CN (.lam CN (v 3)))))

theorem finalBuildComp : Computable finalBuild :=
  lc (tc CN) (lc (tc CN) (ac (ac Computable.id (kc (v 0))) (kc _)))

def launchBuild (t o k : Term) : Term :=
  .app (.app (.app (.lam (.arr CN (M CN)) t) o) (NativeLongAsk.numeral 0)) k

theorem launchBuildComp : Computable (fun p : Term×Term×Term=>launchBuild p.1 p.2.1 p.2.2) :=
  ac (ac (ac (lc (tc (.arr CN (M CN))) Computable.fst) (Computable.fst.comp Computable.snd))
    (kc (NativeLongAsk.numeral 0))) (Computable.snd.comp Computable.snd)

variable (build : Nat→Machine) (hb : Primrec build)
def runPR (p : Nat) (xs : Env) : Part Term := evalTerm (build p) xs

include hb in
theorem runPRPartrec : Partrec₂ (runPR build) :=
  evalTermPartrec.comp (hb.to_comp.comp Computable.fst) Computable.snd

variable (hex : ∀ {n : Nat} (p : PR n) (xs : Fin n→Term),
  eval (build (serial p)) (encode (List.ofFn xs))=Part.some (encode (compileRaw p xs)))

include hex in
theorem runPRExact {n : Nat} (p : PR n) (xs : Fin n→Term) :
    runPR build (serial p) (List.ofFn xs)=Part.some (compileRaw p xs) :=
  evalTermExact _ _ _ (hex p xs)

def stepMachine (p : Nat) : Part Term :=
  (runPR build (serialFailure p) [v 0,v 2]).map stepBuild

include hb in
theorem stepMachinePartrec : Partrec (stepMachine build) :=
  ((runPRPartrec build hb).comp serialFailurePR.to_comp (Computable.const [v 0,v 2])).map
    (stepBuildComp.comp (Computable.snd : Computable (Prod.snd : Nat×Term→Term))).to₂

include hex in
theorem stepMachineExact (p : PR 2) : stepMachine build (serial p)=Part.some (oneStepRaw p) := by
  unfold stepMachine
  rw [serialFailureExact]
  have h := runPRExact build hex (NativeQuery.NativeChronologicalOracle.failure p) (Fin.cases (v 0) (Fin.cases (v 2) Fin.elim0))
  change runPR build (serial (NativeQuery.NativeChronologicalOracle.failure p)) [v 0,v 2]=Part.some (binaryRaw _ (v 0) (v 2)) at h
  rw [h]
  rfl

def fillMachine (one l : Term) : Part Term :=
  (runPR build (serial missing) [weaken (weaken l),v 1]).map (fillBuild one)

include hb in
theorem fillMachinePartrec : Partrec₂ (fillMachine build) := by
  have he : Partrec (fun p : Term×Term=>runPR build (serial missing) [weaken (weaken p.2),v 1]) :=
    (runPRPartrec build hb).comp (Computable.const (serial missing))
      (Computable.list_cons.comp (weakenComputable.comp (weakenComputable.comp Computable.snd)) (Computable.const [v 1]))
  exact he.map (fillBuildComp.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂

include hex in
theorem fillMachineExact (p : PR 2) (l : Term) :
    fillMachine build (oneStepRaw p) l=Part.some (fillRaw p l) := by
  unfold fillMachine
  have h := runPRExact build hex missing (Fin.cases (weaken (weaken l)) (Fin.cases (v 1) Fin.elim0))
  change runPR build (serial missing) [weaken (weaken l),v 1]=Part.some (binaryRaw missing _ _) at h
  rw [h]
  rfl

def launchMachine (p : Nat) (t : Term) : Part Term :=
  (stepMachine build p).bind fun one=>
    (fillMachine build one (succRaw (v 0))).bind fun fo=>
      (fillMachine build one (succRaw (succRaw (v 1)))).map fun fk=>
        launchBuild t (oracleBuild fo) (finalBuild fk)

theorem genericLaunchPartrec (step : Nat→Part Term) (fill : Term→Term→Part Term)
    (u v : Term) (out : Term×Term×Term→Term)
    (hs : Partrec step) (hf : Partrec₂ fill) (hout : Computable out) :
    Partrec₂ (fun p t=>(step p).bind fun one=>
      (fill one u).bind fun fo=>(fill one v).map fun fk=>out (t,fo,fk)) := by
  let A := Nat×Term
  have hp : Partrec (fun a : A=>step a.1) := hs.comp Computable.fst
  have hfo : Partrec (fun p : A×Term=>fill p.2 u) := hf.comp Computable.snd (Computable.const u)
  have hfk : Partrec (fun p : (A×Term)×Term=>fill p.1.2 v) :=
    hf.comp (Computable.snd.comp Computable.fst) (Computable.const v)
  let B := ((A×Term)×Term)×Term
  have ht : Computable (fun p : B=>p.1.1.1.2) := Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
  have ho : Computable (fun p : B=>p.1.2) := Computable.snd.comp Computable.fst
  have hk : Computable (fun p : B=>p.2) := Computable.snd
  have H : Computable (fun p : B=>out (p.1.1.1.2,p.1.2,p.2)) := hout.comp (ht.pair (ho.pair hk))
  exact Partrec.bind hp (Partrec.bind hfo (hfk.map H.to₂).to₂).to₂

section
attribute [local irreducible] launchBuild oracleBuild finalBuild
private theorem finishComp : Computable (fun p : Term×Term×Term=>launchBuild p.1 (oracleBuild p.2.1) (finalBuild p.2.2)) := by
  have ht : Computable (fun p : Term×Term×Term=>p.1) := Computable.fst
  have ho : Computable (fun p : Term×Term×Term=>oracleBuild p.2.1) := oracleBuildComp.comp (Computable.fst.comp Computable.snd)
  have hk : Computable (fun p : Term×Term×Term=>finalBuild p.2.2) := finalBuildComp.comp (Computable.snd.comp Computable.snd)
  exact launchBuildComp.comp (ht.pair (ho.pair hk))

include hb in
theorem launchMachinePartrec : Partrec₂ (launchMachine build) :=
  genericLaunchPartrec _ _ _ _ _ (stepMachinePartrec build hb) (fillMachinePartrec build hb) finishComp
end

include hex in
theorem launchMachineExact (p : PR 2) (t : Term) :
    launchMachine build (serial p) t=Part.some (launchRaw p t) := by
  simp only [launchMachine,stepMachineExact build hex,Part.bind_some,fillMachineExact build hex,Part.map_some]
  rfl

open NativeQuery.NativeRecipeAssembly NativeQuery.NativeCPSRecipe

def readerInstructions {n : Nat} (i : Aperture.Tier.Source.Target.Input n) : List Instruction :=
  instructions (reify (NativeQuery.AddressedGradePrune.gradeRestricted i).typed [])

def fullAssembly (a : Nat×List Instruction) : Part Term :=
  launchMachine build a.1 (assemble a.2).1

include hb in
theorem fullAssemblyPartrec : Partrec (fullAssembly build) :=
  (launchMachinePartrec build hb).comp Computable.fst (Computable.fst.comp (assembleComputable.comp Computable.snd))

include hex in
theorem fullAssemblyExact {n : Nat} (i : Aperture.Tier.Source.Target.Input n) :
    fullAssembly build (serial i.code,readerInstructions i)=Part.some (proofReader i).term := by
  have e : (assemble (readerInstructions i)).1=(NativeQuery.AddressedCPSCompiler.compiledSource i).term := by
    rw [readerInstructions,assembleExact]
    exact (reifyExact (NativeQuery.AddressedGradePrune.gradeRestricted i).typed []).1
  rw [fullAssembly,launchMachineExact build hex,e]
  exact congrArg Part.some (launchExact i.code (NativeQuery.AddressedCPSCompiler.compiledSource i)).symm

/-- Uniform actual numerical recursive machine for the complete native
assembly backend, on a serialized comparator and finite instruction list. -/
theorem fullAssemblyMachine : ∃ c : Machine,
    ∀ {n : Nat} (i : Aperture.Tier.Source.Target.Input n),
      eval c (encode (serial i.code,readerInstructions i))=Part.some (encode (proofReader i).term) := by
  obtain ⟨F,hprim,hF⟩ := NativeQuery.RawPRMachineFold.allPrograms
  obtain ⟨c,hc⟩ := exists_code.mp (fullAssemblyPartrec F hprim)
  refine ⟨c,fun i=>?_⟩
  rw [hc]
  change ((decode (α:=Nat×List Instruction) (encode (serial i.code,readerInstructions i)) : Option (Nat×List Instruction)) : Part (Nat×List Instruction)).bind (fun a=>(fullAssembly F a).map encode)=_
  rw [encodek]
  rw [Part.coe_some,Part.bind_some,fullAssemblyExact F hF,Part.map_some]

theorem fullAssemblyHistoricalMachine : ∃ c : Machine,
    ∀ {n : Nat} (i : Aperture.Tier.Source.Target.Input n),
      eval c (encode (serial i.code,readerInstructions i))=
        Part.some (NativeLongAsk.FinitePlan.Numeric.HistoricalCodec.tCode (proofReader i).term) := by
  obtain ⟨c,hc⟩ := fullAssemblyMachine
  refine ⟨c,fun i=>?_⟩
  rw [hc]
  exact congrArg Part.some (NativeQuery.NativeSourceReceiptExact.termCodeEq _)

#print axioms fullAssemblyHistoricalMachine
#print axioms launchMachinePartrec
#print axioms launchMachineExact
#print axioms fullAssemblyMachine
end NativeQuery.NativeLaunchAssemblyMachine

