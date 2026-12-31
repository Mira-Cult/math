import NativeRawRosterCode
import NativeQueryComputability.CanonicalCoding
import ArithmeticCodingMathlib.ComputableListFold
import ArithmeticCodingMathlib.LiteralPRSound

namespace NativeQuery.NativeRawReceiptComputable
open NativeLongAsk NativeLongAsk.ReceiptProofPlan.Numeric
open NativeQuery.NativeRawRosterCode NativeQuery.NativeRawRootRoster
open NativeQuery.NativeSyntaxPrimcodable
open Aperture Aperture.Bridge Aperture.Code Aperture.ComputabilityBridge
open scoped NativeQuery.NativeSyntaxPrimcodable
attribute [local irreducible] syntaxFlagPR sourceRelPR

/-- Actual historical source-receipt encoding, not an alternate enumeration. -/
def validReceiptCode (n : Nat) : Nat :=
  if unary (syntaxFlagPR .source) n=1 then n+1 else 0

theorem unaryNumericPrim (p : PR 1) : Primrec (unary p) := by
  refine (unaryPrim p).of_eq ?_
  intro n
  unfold unary
  congr 1
  funext i
  have e : i=0 := Fin.eq_zero i
  subst i
  rfl

theorem validReceiptCodePrim : Primrec validReceiptCode := by
  exact Primrec.ite ((Primrec.eq.comp (unaryNumericPrim (syntaxFlagPR .source)) (Primrec.const 1))) Primrec.succ (Primrec.const 0)

theorem validReceiptCodeExact (n : Nat) :
    @Encodable.encode (Option SourceReceipt) (letI := traceEncoding; inferInstance)
      (traceEncoding.decode n)=validReceiptCode n := by
  change @Encodable.encode (Option SourceReceipt) (letI := traceEncoding; inferInstance)
    (decSource (treeDecode n))=_
  have h : unary (syntaxFlagPR .source) n=1 ↔ (decSource (treeDecode n)).isSome=true :=
    actualSyntaxFlagExact .source n
  cases e : decSource (treeDecode n) with
  | none=>simp [validReceiptCode,h,e]
  | some r=>
    have he : sourceCode r=n := by rw [sourceCode,encSource_of_dec e,treeDecode_inverse]
    simp only [validReceiptCode,h,e,Option.isSome_some,ite_true]
    change sourceCode r+1=n+1
    rw [he]

local instance : Primcodable SourceReceipt :=
  { toEncodable := traceEncoding
    prim := (Primrec.nat_iff.mp validReceiptCodePrim).of_eq (fun n=>(validReceiptCodeExact n).symm) }

def beforeNumber (r : SourceReceipt) : Nat := rawL (sourceCode r)
def afterNumber (r : SourceReceipt) : Nat := rawL (rawR (sourceCode r))
def okNumber (r : SourceReceipt) : Bool := unary sourceRelPR (sourceCode r)==1

theorem beforeNumberPrim : Primrec beforeNumber :=
  (unaryNumericPrim leftPR).comp Primrec.encode |>.of_eq fun _r=>rfl
theorem afterNumberPrim : Primrec afterNumber :=
  ((unaryNumericPrim leftPR).comp ((unaryNumericPrim rightPR).comp Primrec.encode)).of_eq fun _r=>rfl
theorem okNumberPrim : Primrec okNumber :=
  Primrec.beq.comp ((unaryNumericPrim sourceRelPR).comp Primrec.encode) (Primrec.const 1)

def traceNumericStep (s : Option Nat) (r : SourceReceipt) : Option Nat :=
  if s=some (beforeNumber r) ∧ okNumber r=true then some (afterNumber r) else none

theorem traceNumericStepPrim : Primrec₂ traceNumericStep := by
  apply Primrec₂.mk
  exact Primrec.ite
    ((Primrec.eq.comp Primrec.fst (Primrec.option_some.comp (beforeNumberPrim.comp Primrec.snd))).and
      (Primrec.eq.comp (okNumberPrim.comp Primrec.snd) (Primrec.const true)))
    (Primrec.option_some.comp (afterNumberPrim.comp Primrec.snd)) (Primrec.const none)

def traceNumeric (t : Term) (p : List SourceReceipt) : Option Nat :=
  p.foldl traceNumericStep (some (termCode t))

theorem traceNumericComputable : Computable₂ traceNumeric := by
  apply Computable₂.mk
  exact Computable.listFoldl (fun p : Term×List SourceReceipt=>p.2)
    (fun p=>some (termCode p.1)) (fun _ s r=>traceNumericStep s r)
    Computable.snd (Computable.option_some.comp (Computable.encode.comp Computable.fst))
    (traceNumericStepPrim.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))

theorem traceFail (p : List SourceReceipt) : p.foldl traceNumericStep none=none := by
  induction p with
  | nil=>rfl
  | cons r rs ih=>simp [traceNumericStep,ih]

theorem traceNumericExact (t : Term) (p : List SourceReceipt) :
    traceNumeric t p=(traceCheck t p).map termCode := by
  induction p generalizing t with
  | nil=>rfl
  | cons r rs ih=>
    have bf := (sourceReceiptFields r).1
    have af := (sourceReceiptFields r).2.1
    have hr := actualSourceExact r
    have he : termCode t=termCode r.before ↔ r.before=t :=
      termCode_eq_iff.trans eq_comm
    simp only [traceNumeric,List.foldl_cons,traceNumericStep,beforeNumber,afterNumber,okNumber,bf,af,hr,
      Option.some.injEq,he,traceCheck]
    by_cases h : r.before=t ∧ r.ok=true
    · have a := h.1
      have b := h.2
      simp [a,b,bCode]
      exact ih r.after
    · have e : ¬(r.before=t ∧ (bCode r.ok == 1)=true) := by simpa [bCode] using h
      rw [ite_eq_right h,ite_eq_right e]
      simp [traceFail]

#print axioms validReceiptCodeExact
#print axioms traceNumericComputable
#print axioms traceNumericExact
end NativeQuery.NativeRawReceiptComputable
