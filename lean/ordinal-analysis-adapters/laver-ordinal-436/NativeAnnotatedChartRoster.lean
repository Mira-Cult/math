import NativeAnnotatedProofComputable
import NativeUniformChartComputable

namespace NativeQuery.NativeAnnotatedChartRoster
open NativeLongAsk NativeLongAsk.ReceiptProofPlan.Numeric
open NativeLongAsk.FinitePlan.Numeric NativeLongAsk.FinitePlan.Numeric.HistoricalCodec
open NativeQuery.NativeAnnotatedProofRoster NativeQuery.NativeAnnotatedProofComputable
open NativeQuery.NativeRawRootRoster NativeQuery.NativeRawCertificate NativeQuery.NativeRawReceiptComputable
open NativeQuery.NativeRawScopeComputable NativeQuery.NativeIntrinsicBlockRank
open NativeLongAsk.HistoricalQuietGraph
open NativeQuery.NativeSyntaxPrimcodable
open Aperture.Bridge Aperture.Code
open scoped NativeQuery.NativeSyntaxPrimcodable
attribute [local irreducible] HistoricalCodec.quietPR

local instance : Primcodable SourceReceipt :=
  { toEncodable := NativeQuery.NativeRawRosterCode.traceEncoding
    prim := (Primrec.nat_iff.mp validReceiptCodePrim).of_eq (fun n=>(validReceiptCodeExact n).symm) }

def initialResult (g : Nat) (p : List Instruction) : Option Term := do
  let s ← run (g+2) ([],[]) p
  let j ← s.2[0]?
  if j.1=[] ∧ j.2.1=[] then some j.2.2.1 else none

theorem initialResultSound {g : Nat} {p : List Instruction} {t : Term}
    (h : initialResult g p=some t) : ∃ a, RawTypedFwd (g+2) (fun _=>0) [] t a := by
  unfold initialResult at h
  cases e : run (g+2) ([],[]) p with
  | none=>simp [e] at h
  | some s=>
    have hs := runSound (by simp [StateValid] : StateValid (g+2) ([],[])) e
    cases ej : s.2[0]? with
    | none=>simp [e,ej] at h
    | some j=>
      simp [e,ej] at h
      obtain ⟨he,ht⟩:=h
      have hm : j∈s.2 := List.mem_of_getElem? ej
      exact ⟨j.2.2.2,by simpa [TValid,he.1,he.2,ht] using hs.2 j hm⟩

theorem initialResultComplete {g : Nat} {t : Term} {a : Ty}
    (h : RawTypedFwd (g+2) (fun _=>0) [] t a) : ∃ p, initialResult g p=some t := by
  obtain ⟨p,hp⟩:=tComplete h [] rfl ([],[])
  exact ⟨p,by simp [initialResult,hp]⟩

def rootTail (t : Term) (trace : List SourceReceipt) : Option Nat :=
  if scopeTm 0 0 t then
    (traceNumeric t trace).bind (fun c=>if unary HistoricalCodec.quietPR c=1 then some c else none)
  else none

theorem rootTailExact (t : Term) (trace : List SourceReceipt) :
    rootTail t trace=(if scopeTm 0 0 t then
      (traceCheck t trace).bind (fun u=>if unary HistoricalCodec.quietPR (HistoricalCodec.tCode u)=1 then some (HistoricalCodec.tCode u) else none)
      else none) := by
  unfold rootTail
  rw [traceNumericExact]
  cases e : traceCheck t trace with
  | none=>simp
  | some u=>
    have he : termCode u=HistoricalCodec.tCode u := NativeQuery.NativeSourceReceiptExact.termCodeEq u
    simp [he]

def checkedRoot (g : Nat) (p : List Instruction) (trace : List SourceReceipt) : Option Nat :=
  (initialResult g p).bind (fun t=>rootTail t trace)

theorem checkedRootSound {g : Nat} {p : List Instruction} {trace : List SourceReceipt} {c : Nat}
    (h : checkedRoot g p trace=some c) : ∃ q : HistoricalQuietGraph.State, GradeRoot (g+2) q ∧ stateCode q=c := by
  cases e : initialResult g p with
  | none=>simp [checkedRoot,e] at h
  | some t=>
    obtain ⟨a,ha⟩:=initialResultSound e
    obtain ⟨cert,hcert⟩:=checkComplete ha
    apply rootCheckSound (p:=cert) (trace:=trace)
    simpa [checkedRoot,e,rootTailExact,rootCheck,hcert] using h

theorem checkedRootComplete {g : Nat} (q : HistoricalQuietGraph.State) (h : GradeRoot (g+2) q) :
    ∃ p trace, checkedRoot g p trace=some (stateCode q) := by
  obtain ⟨cert,trace,hcert⟩:=rootCheckComplete q h
  cases e : check (g+2) (fun _=>0) [] cert with
  | none=>simp [rootCheck,e] at hcert
  | some r=>
    obtain ⟨t,a⟩:=r
    obtain ⟨p,hp⟩:=initialResultComplete (checkSound e)
    refine ⟨p,trace,?_⟩
    simpa [checkedRoot,hp,rootTailExact,rootCheck,e] using hcert

def rootEntry (g n : Nat) : Option Nat := do
  let (p,trace) ← Encodable.decode (α:=List Instruction×List SourceReceipt) n
  checkedRoot g p trace

theorem rootEntrySound {g n c : Nat} (h : rootEntry g n=some c) :
    ∃ q : HistoricalQuietGraph.State, GradeRoot (g+2) q ∧ stateCode q=c := by
  cases e : Encodable.decode (α:=List Instruction×List SourceReceipt) n with
  | none=>simp [rootEntry,e] at h
  | some r=>obtain ⟨p,trace⟩:=r; exact checkedRootSound (by simpa [rootEntry,e] using h)

theorem rootEntryComplete {g : Nat} (q : HistoricalQuietGraph.State) (h : GradeRoot (g+2) q) :
    ∃ n, rootEntry g n=some (stateCode q) := by
  obtain ⟨p,trace,hp⟩:=checkedRootComplete q h
  exact ⟨Encodable.encode (p,trace),by simp [rootEntry,hp]⟩

def roster (g : Nat) : RootRoster g where
  entry := rootEntry g
  sound _ _ := rootEntrySound
  complete := rootEntryComplete

theorem initialResultC : Computable₂ initialResult := by
  apply Computable₂.mk
  let X := Nat×List Instruction
  have hrun := runC.comp ((twoC (Computable.fst : Computable (Prod.fst : X→Nat))).pair
    ((Computable.const (([],[]) : NativeQuery.NativeAnnotatedProofRoster.State)).pair Computable.snd))
  have h : Computable (fun j : TJudgment=> if j.1=[] ∧ j.2.1=[] then some j.2.2.1 else none) :=
    (Computable.cond (andC (eqC Computable.fst (Computable.const []))
      (eqC (Computable.fst.comp Computable.snd) (Computable.const [])))
      (someC (Computable.fst.comp (Computable.snd.comp Computable.snd))) (Computable.const none)).of_eq
        (fun j=>by simp)
  have hp : Computable (fun s : NativeQuery.NativeAnnotatedProofRoster.State=>s.2[0]?) :=
    Computable.list_getElem?.comp Computable.snd (Computable.const 0)
  have h' : Computable (fun s : NativeQuery.NativeAnnotatedProofRoster.State=>s.2[0]?.bind (fun j=>if j.1=[] ∧ j.2.1=[] then some j.2.2.1 else none)) :=
    Computable.option_bind hp (h.comp Computable.snd).to₂
  exact (Computable.option_bind hrun (h'.comp Computable.snd).to₂).of_eq (fun _=>rfl)

theorem rootTailC : Computable₂ rootTail := by
  apply Computable₂.mk
  let X := Term×List SourceReceipt
  have hscope : Computable (fun p : X=>scopeTm 0 0 p.1) :=
    scopeTmPrim.to_comp.comp ((Computable.const 0).pair ((Computable.const 0).pair Computable.fst))
  have hquiet : Computable (fun c : Nat=>if unary HistoricalCodec.quietPR c=1 then some c else none) :=
    (Primrec.ite (Primrec.eq.comp (unaryNumericPrim HistoricalCodec.quietPR) (Primrec.const 1))
      Primrec.option_some (Primrec.const none)).to_comp
  exact (Computable.cond hscope (Computable.option_bind traceNumericComputable (hquiet.comp Computable.snd).to₂)
    (Computable.const none)).of_eq (fun p=>by simp [rootTail])

theorem checkedRootC : Computable (fun p : Nat×List Instruction×List SourceReceipt=>checkedRoot p.1 p.2.1 p.2.2) :=
  Computable.option_bind (initialResultC.comp Computable.fst (Computable.fst.comp Computable.snd))
    (rootTailC.comp Computable.snd (Computable.snd.comp (Computable.snd.comp Computable.fst))).to₂

theorem rootEntryC : Computable₂ rootEntry := by
  apply Computable₂.mk
  exact Computable.option_bind (Computable.decode.comp Computable.snd)
    (checkedRootC.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂

#print axioms rootEntrySound
#print axioms rootEntryComplete
#print axioms rootEntryC
end NativeQuery.NativeAnnotatedChartRoster
