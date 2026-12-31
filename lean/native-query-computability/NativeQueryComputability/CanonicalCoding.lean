import ArithmeticCodingMathlib.SyntaxPR
import NativeReceiptRelationalProof
import NativeSourceReceiptExact
import Mathlib.Computability.PartrecCode


/-! A recursive numerical implementation of native term renaming,
using the existing exact finite relational checker. No dependent
typing derivations occur in the machine input or output. -/
namespace NativeQuery.NativeSyntaxShiftMachine
open Aperture Aperture.Bridge Aperture.Batch Aperture.KB
open Aperture.Code (unary iterate)
open Aperture.ComputabilityBridge
open NativeLongAsk NativeLongAsk.ReceiptProofPlan.Numeric
open NativeLongAsk.ReceiptProofPlan
open Nat.Partrec.Code
attribute [local irreducible] relWorkStepPR syntaxFlagPR NativeLongAsk.termCode checkTermShift
set_option maxHeartbeats 200000
set_option maxRecDepth 5000

def flagWith (p : PR 1) (a : Nat) : Bool := unary p a==1
theorem flagWithPR (p : PR 1) : Primrec (flagWith p) := by
  have h : Primrec (unary p) := (unaryPrim p).of_eq fun n=>by
    unfold unary
    congr 1
    funext i
    exact Fin.cases rfl (fun j=>j.elim0) i
  exact Primrec.beq.comp h (Primrec.const 1)
def termFlag := flagWith (syntaxFlagPR .term)
theorem termFlagPR : Primrec termFlag := flagWithPR _


theorem termFlagExact (a : Nat) : termFlag a=true ↔ ∃ t : Term, termCode t=a := by
  rw [termFlag,flagWith,beq_iff_eq,actualSyntaxFlagExact]
  change (decTerm (treeDecode a)).isSome=true ↔ _
  constructor
  · intro h
    obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp h
    exact ⟨t,by rw [termCode,encTerm_of_dec ht,treeDecode_inverse]⟩
  · rintro ⟨t,rfl⟩
    simp [termCode,tree_roundtrip,rtTerm]


#print axioms termFlagExact
end NativeQuery.NativeSyntaxShiftMachine


/-! Numeric constructors for the actual native type/term coding.
All constructors preserve the existing historical code ABI. -/
namespace NativeQuery.NativeSyntaxNumbers
open Aperture.Bridge Aperture.ComputabilityBridge
open Aperture.Code (unary)
open NativeLongAsk NativeLongAsk.ReceiptProofPlan.Numeric
attribute [local irreducible] atomPR forkPR NativeLongAsk.termCode NativeLongAsk.tyCode NativeLongAsk.kindCode
set_option maxHeartbeats 200000
set_option maxRecDepth 5000

def atom (n : Nat) := unary atomPR n
def fork (a b : Nat) := test forkPR a b
theorem atomPRProof : Primrec atom := (unaryPrim atomPR).of_eq fun n=>by
  unfold atom unary
  congr 1
  funext i
  exact Fin.cases rfl (fun j=>j.elim0) i
theorem forkPRProof : Primrec₂ fork := binaryPrim _

def unNode (tag a : Nat) := fork a (atom tag)
def binNode (tag a b : Nat) := fork a (fork b (atom tag))
theorem unNodePR : Primrec₂ unNode :=
  forkPRProof.comp Primrec.snd (atomPRProof.comp Primrec.fst)
theorem binNodePR : Primrec (fun a : Nat × Nat × Nat=>binNode a.1 a.2.1 a.2.2) :=
  forkPRProof.comp (Primrec.fst.comp Primrec.snd)
    (forkPRProof.comp (Primrec.snd.comp Primrec.snd) (atomPRProof.comp Primrec.fst))

def var (i : Nat) := unNode 0 (atom i)
def app (a b : Nat) := binNode 2 a b
def lam (a b : Nat) := binNode 1 a b
def gen (k b : Nat) := binNode 3 k b
def spec (f a : Nat) := binNode 4 f a
def tyArr (a b : Nat) := binNode 1 a b
def tyAll (k b : Nat) := binNode 2 k b
def tyLam (k b : Nat) := binNode 3 k b
def tyApp (f a : Nat) := binNode 4 f a

theorem varPR : Primrec var := unNodePR.comp (Primrec.const _) atomPRProof
theorem appPR : Primrec₂ app := binNodePR.comp (Primrec.pair (Primrec.const _) Primrec.id)
theorem lamPR : Primrec₂ lam := binNodePR.comp (Primrec.pair (Primrec.const _) Primrec.id)
theorem genPR : Primrec₂ gen := binNodePR.comp (Primrec.pair (Primrec.const _) Primrec.id)
theorem specPR : Primrec₂ spec := binNodePR.comp (Primrec.pair (Primrec.const _) Primrec.id)
theorem tyArrPR : Primrec₂ tyArr := lamPR
theorem tyAllPR : Primrec₂ tyAll := appPR
theorem tyLamPR : Primrec₂ tyLam := genPR
theorem tyAppPR : Primrec₂ tyApp := specPR

theorem varExact (i : Nat) : var i=termCode (.var i) := by
  unfold var unNode atom fork
  rw [termCode_var,rawVar,atomPR_correct,atomPR_correct]
theorem appExact (a b : Term) : app (termCode a) (termCode b)=termCode (.app a b) := by
  unfold app binNode atom fork
  rw [termCode_app,rawBin,atomPR_correct]
theorem lamExact (a : Ty) (b : Term) : lam (tyCode a) (termCode b)=termCode (.lam a b) := by
  unfold lam binNode atom fork
  rw [termCode_lam,rawBin,atomPR_correct]
theorem genExact (k : Kind) (b : Term) : gen (kindCode k) (termCode b)=termCode (.gen k b) := by
  unfold gen binNode atom fork
  rw [termCode_gen,rawBin,atomPR_correct]
theorem specExact (f : Term) (a : Ty) : spec (termCode f) (tyCode a)=termCode (.spec f a) := by
  unfold spec binNode atom fork
  rw [termCode_spec,rawBin,atomPR_correct]
theorem tyArrExact (a b : Ty) : tyArr (tyCode a) (tyCode b)=tyCode (.arr a b) := by
  unfold tyArr binNode atom fork
  rw [tyCode_arr,rawBin,atomPR_correct]
theorem tyAllExact (k : Kind) (b : Ty) : tyAll (kindCode k) (tyCode b)=tyCode (.all k b) := by
  unfold tyAll binNode atom fork
  rw [tyCode_all,rawBin,atomPR_correct]

def iterBody (n : Nat) : Nat := n.rec (var 0) fun _ r=>app (var 1) r
theorem iterBodyPR : Primrec iterBody := by
  have h := Primrec.nat_rec (Primrec.const (α:=Unit) (var 0))
    (Primrec.to₂ (appPR.comp (Primrec.const (var 1)) (Primrec.snd.comp Primrec.snd)))
  exact h.comp (Primrec.const ()) Primrec.id
theorem iterBodyExact (n : Nat) : iterBody n=termCode (NativeLongAsk.iterateBody n) := by
  induction n with
  | zero=>exact varExact _
  | succ n ih=>
    change app (var 1) (iterBody n)=termCode (.app (.var 1) (NativeLongAsk.iterateBody n))
    rw [varExact,ih,appExact]

def numeral (n : Nat) := gen (kindCode .star) (lam (tyCode (.arr (.var 0) (.var 0))) (lam (tyCode (.var 0)) (iterBody n)))
theorem numeralPRProof : Primrec numeral :=
  genPR.comp (Primrec.const _) (lamPR.comp (Primrec.const _) (lamPR.comp (Primrec.const _) iterBodyPR))
theorem numeralExact (n : Nat) : numeral n=termCode (NativeLongAsk.numeral n) := by
  unfold numeral NativeLongAsk.numeral
  rw [iterBodyExact,lamExact,lamExact,genExact]

#print axioms numeralPRProof
#print axioms numeralExact
end NativeQuery.NativeSyntaxNumbers


/-! Primcodable instances using the existing canonical historical
numeric ABI, rather than an unrelated enumeration of syntax trees. -/
namespace NativeQuery.NativeSyntaxPrimcodable
open NativeLongAsk NativeLongAsk.ReceiptProofPlan.Numeric
open NativeQuery.NativeSyntaxShiftMachine
open NativeQuery.NativeSyntaxNumbers
open Aperture.Bridge
open Aperture.Code (unary)
open Aperture.ComputabilityBridge
attribute [local irreducible] flagWith syntaxFlagPR
set_option maxHeartbeats 200000
set_option maxRecDepth 5000

@[instance_reducible] def termEncoding : Encodable Term where
  encode := termCode
  decode n := decTerm (treeDecode n)
  encodek t := by simp [termCode,tree_roundtrip,rtTerm]
@[instance_reducible] def typeEncoding : Encodable Ty where
  encode := tyCode
  decode n := decTy (treeDecode n)
  encodek t := by simp [tyCode,tree_roundtrip,rtTy]
@[instance_reducible] def kindEncoding : Encodable Kind where
  encode := kindCode
  decode n := decKind (treeDecode n)
  encodek t := by simp [kindCode,tree_roundtrip,rtKind]

def validCode (s : SynSort) (n : Nat) : Nat :=
  bif flagWith (syntaxFlagPR s) n then n+1 else 0
theorem validCodePR (s : SynSort) : Primrec (validCode s) :=
  Primrec.cond (flagWithPR (syntaxFlagPR s)) Primrec.succ (Primrec.const 0)
theorem validTermCode (n : Nat) :
    @Encodable.encode (Option Term) (letI := termEncoding; inferInstance)
      (termEncoding.decode n)=validCode .term n := by
  change @Encodable.encode (Option Term) (letI := termEncoding; inferInstance)
    (decTerm (treeDecode n))=_
  have h : flagWith (syntaxFlagPR .term) n=true ↔ (decTerm (treeDecode n)).isSome=true :=
    by rw [flagWith,beq_iff_eq,actualSyntaxFlagExact]; rfl
  cases e : decTerm (treeDecode n) with
  | none=> have hn : ¬flagWith (syntaxFlagPR .term) n=true := by simp [h,e]
           have hf := Bool.eq_false_of_not_eq_true hn
           simp [validCode,hf]
  | some t=>
    have ht : termCode t=n := by rw [termCode,encTerm_of_dec e,treeDecode_inverse]
    have hy : flagWith (syntaxFlagPR .term) n=true := by simp [h,e]
    simp only [validCode,hy,Bool.cond_true]
    change termCode t+1=n+1
    rw [ht]

theorem validTypeCode (n : Nat) :
    @Encodable.encode (Option Ty) (letI := typeEncoding; inferInstance)
      (typeEncoding.decode n)=validCode .ty n := by
  change @Encodable.encode (Option Ty) (letI := typeEncoding; inferInstance)
    (decTy (treeDecode n))=_
  have h : flagWith (syntaxFlagPR .ty) n=true ↔ (decTy (treeDecode n)).isSome=true :=
    by rw [flagWith,beq_iff_eq,actualSyntaxFlagExact]; rfl
  cases e : decTy (treeDecode n) with
  | none=> have hn : ¬flagWith (syntaxFlagPR .ty) n=true := by simp [h,e]
           have hf := Bool.eq_false_of_not_eq_true hn
           simp [validCode,hf]
  | some t=>
    have ht : tyCode t=n := by rw [tyCode,encTy_of_dec e,treeDecode_inverse]
    have hy : flagWith (syntaxFlagPR .ty) n=true := by simp [h,e]
    simp only [validCode,hy,Bool.cond_true]
    change tyCode t+1=n+1
    rw [ht]

theorem validKindCode (n : Nat) :
    @Encodable.encode (Option Kind) (letI := kindEncoding; inferInstance)
      (kindEncoding.decode n)=validCode .kind n := by
  change @Encodable.encode (Option Kind) (letI := kindEncoding; inferInstance)
    (decKind (treeDecode n))=_
  have h : flagWith (syntaxFlagPR .kind) n=true ↔ (decKind (treeDecode n)).isSome=true :=
    by rw [flagWith,beq_iff_eq,actualSyntaxFlagExact]; rfl
  cases e : decKind (treeDecode n) with
  | none=> have hn : ¬flagWith (syntaxFlagPR .kind) n=true := by simp [h,e]
           have hf := Bool.eq_false_of_not_eq_true hn
           simp [validCode,hf]
  | some t=>
    have ht : kindCode t=n := by rw [kindCode,encKind_of_dec e,treeDecode_inverse]
    have hy : flagWith (syntaxFlagPR .kind) n=true := by simp [h,e]
    simp only [validCode,hy,Bool.cond_true]
    change kindCode t+1=n+1
    rw [ht]

scoped instance termPrimcodable : Primcodable Term :=
  { toEncodable := termEncoding, prim := (Primrec.nat_iff.mp (validCodePR .term)).of_eq fun n=>(validTermCode n).symm }
scoped instance tyPrimcodable : Primcodable Ty :=
  { toEncodable := typeEncoding, prim := (Primrec.nat_iff.mp (validCodePR .ty)).of_eq fun n=>(validTypeCode n).symm }
scoped instance kindPrimcodable : Primcodable Kind :=
  { toEncodable := kindEncoding, prim := (Primrec.nat_iff.mp (validCodePR .kind)).of_eq fun n=>(validKindCode n).symm }


#print axioms termPrimcodable
#print axioms tyPrimcodable
#print axioms kindPrimcodable
end NativeQuery.NativeSyntaxPrimcodable

namespace NativeQuery.NativeSyntaxPrimcodable
open NativeLongAsk NativeLongAsk.ReceiptProofPlan.Numeric NativeQuery.NativeSyntaxNumbers
open scoped NativeQuery.NativeSyntaxPrimcodable

theorem termVarPR : Primrec Term.var := Primrec.encode_iff.mp (varPR.of_eq varExact)
theorem termAppPR : Primrec₂ Term.app :=
  Primrec₂.encode_iff.mp (Primrec₂.mk <| (appPR.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)).of_eq fun a=>appExact a.1 a.2)
theorem termLamPR : Primrec₂ Term.lam :=
  Primrec₂.encode_iff.mp (Primrec₂.mk <| (lamPR.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)).of_eq fun a=>lamExact a.1 a.2)
theorem termGenPR : Primrec₂ Term.gen :=
  Primrec₂.encode_iff.mp (Primrec₂.mk <| (genPR.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)).of_eq fun a=>genExact a.1 a.2)
theorem termSpecPR : Primrec₂ Term.spec :=
  Primrec₂.encode_iff.mp (Primrec₂.mk <| (specPR.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)).of_eq fun a=>specExact a.1 a.2)
theorem arrPR : Primrec₂ Ty.arr :=
  Primrec₂.encode_iff.mp (Primrec₂.mk <| (tyArrPR.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)).of_eq fun a=>tyArrExact a.1 a.2)
theorem allPR : Primrec₂ Ty.all :=
  Primrec₂.encode_iff.mp (Primrec₂.mk <| (tyAllPR.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)).of_eq fun a=>tyAllExact a.1 a.2)
theorem numeralPR : Primrec NativeLongAsk.numeral :=
  Primrec.encode_iff.mp (numeralPRProof.of_eq numeralExact)

#print axioms termAppPR
#print axioms numeralPR
end NativeQuery.NativeSyntaxPrimcodable

namespace NativeQuery.NativeSyntaxPrimcodable
open NativeLongAsk NativeLongAsk.ReceiptProofPlan.Numeric
open NativeQuery.NativeSyntaxNumbers
open scoped NativeQuery.NativeSyntaxPrimcodable

theorem kindArrExact (a b : Kind) : lam (kindCode a) (kindCode b)=kindCode (.arr a b) := by
  unfold lam binNode fork atom kindCode
  simp [encKind,treeCode_fork_tag,NativeLongAsk.ReceiptProofPlan.Numeric.treeCode_atom_tag,atomPR_correct]

theorem kindArrPR : Primrec₂ Kind.arr :=
  Primrec₂.encode_iff.mp (Primrec₂.mk <| (lamPR.comp (Primrec.encode.comp Primrec.fst)
    (Primrec.encode.comp Primrec.snd)).of_eq fun a=>kindArrExact a.1 a.2)

theorem levelKindPR : Primrec levelKind := by
  have h := Primrec.nat_rec (Primrec.const (α:=Unit) Kind.star)
    (Primrec.to₂ (kindArrPR.comp (Primrec.snd.comp Primrec.snd) (Primrec.const Kind.star)))
  refine (h.comp (Primrec.const ()) Primrec.id).of_eq fun n=>?_
  induction n with |zero=>rfl |succ n ih=>exact congrArg (fun k=>Kind.arr k Kind.star) ih

#print axioms levelKindPR
end NativeQuery.NativeSyntaxPrimcodable

