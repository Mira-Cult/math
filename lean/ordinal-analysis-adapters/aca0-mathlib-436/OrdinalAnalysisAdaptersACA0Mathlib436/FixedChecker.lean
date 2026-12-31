import L2LogicMathlib436.ProofNumeric
import OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursiveABI
import OrdinalAnalysis.Adapters
import ArithmeticCodingMathlib.PrimrecBridge

/-! A complete numerical checker dictionary for ACA0 with one fixed
extra axiom. Both proof and judgment use the original canonical codecs;
all raw codes are checked, not merely the image of the encoder. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalAnalysisAdaptersACA0Fixed
open OrdinalAnalysis OrdinalAnalysis.Adapters
open L2Logic L2Logic.L2 L2Logic.ACA0 L2Logic.CodedOmega
open Aperture.Bridge Aperture.Code
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open Aperture.Graded.PrimitiveDescent.Index

def extraPred (e : L2.Form) (p : L2.Form) : Prop := p=e
def extraCheck (e : L2.Form) (p : L2.Form) : Bool := decide (p=e)
theorem extraExact (e : L2.Form) (p : L2.Form) : extraCheck e p=true ↔ extraPred e p := by simp [extraCheck,extraPred]

def calculus (e : L2.Form) : Calculus where
  name := "Classical Hilbert ACA0 with one fixed extra axiom"
  Formula := L2.Form
  Judgment := L2.Form
  Proof := Certificate
  closed := id
  checks := Certificate.check (extraCheck e)
  accepts := Certificate.Accepts (extraPred e)

def proofCodec (e : L2.Form) : Capability.Realization.ProofCodec (calculus e) where
  encode := Certificate.encode
  decode := Certificate.decode
  decodeEncode := Certificate.decode_encode
  canonical := fun _ _ h=>Certificate.encode_of_decode h

def judgmentCodec (e : L2.Form) : Capability.Realization.JudgmentCodec (calculus e) where
  encode := encodeFormula
  decode := decodeFormula
  decodeEncode := decodeFormula_encode
  canonical := fun _ _ h=>encodeFormula_of_decode h

def checkedPair (extra : L2.Form) (p j : Nat) : Bool :=
  canonicalFormulaCode j && checkRaw (formCode extra) p (unpair j).2

theorem checkedPair_prim (e : L2.Form) : Primrec₂ (checkedPair e) :=
  Primrec.and.comp (canonicalFormulaCode_prim.comp Primrec.snd)
    (checkRaw_prim.comp ((Primrec.const (formCode e)).pair
      (Primrec.fst.pair (Primrec.snd.comp (unpair_prim.comp Primrec.snd)))))

theorem checkedPair_exact (e : L2.Form) (p j : Nat) :
    checkedPair e p j=true ↔ Calculus.RawAccepted (calculus e) (proofCodec e) (judgmentCodec e) p j := by
  cases ej : decodeFormula j with
  | none =>
    have hc : canonicalFormulaCode j=false := by
      cases h : canonicalFormulaCode j
      · rfl
      · obtain ⟨q,hq⟩:=(canonicalFormulaCode_exact j).mp h
        rw [ej] at hq; contradiction
    simp [checkedPair,hc,Calculus.RawAccepted,judgmentCodec,ej]
  | some q =>
    have hc := (canonicalFormulaCode_exact j).mpr ⟨q,ej⟩
    have eq := encodeFormula_of_decode ej
    have eb : (unpair j).2=formCode q := by rw [←eq]; simp [encodeFormula]
    unfold checkedPair
    rw [hc,eb,Bool.true_and,checkRaw_exact]
    constructor
    · intro h
      obtain ⟨c,ec,hc⟩:=(Certificate.checkNatExact (extraExact e) p q).mp h
      refine ⟨c,q,?_ ,ej,hc⟩
      change Certificate.decode p=some c
      rw [←ec]
      exact Certificate.decode_encode c
    · rintro ⟨c,f,ep,ef,h⟩
      change decodeFormula j=some f at ef
      have eqf : f=q := Option.some.inj (ef.symm.trans ej)
      subst f
      change Certificate.decode p=some c at ep
      exact (Certificate.checkNatExact (extraExact e) p q).mpr ⟨c,Certificate.encode_of_decode ep,h⟩

def numericalTest (e : L2.Form) (n : Nat) : Nat :=
  bif checkedPair e (unpair n).1 (unpair n).2 then 1 else 0

theorem numericalTest_prim (e : L2.Form) : Primrec (numericalTest e) :=
  Primrec.cond ((checkedPair_prim e).comp (Primrec.fst.comp unpair_prim) (Primrec.snd.comp unpair_prim)) (Primrec.const 1) (Primrec.const 0)

theorem literalChecker (e : L2.Form) : ∃ p : PR 1, ∀ n, unary p n=numericalTest e n := by
  have h : Primrec (fun v : List.Vector Nat 1=> numericalTest e (v.get 0)) :=
    (numericalTest_prim e).comp (Primrec.vector_get.comp Primrec.id (Primrec.const (0:Fin 1)))
  obtain ⟨p,hp⟩:=Aperture.ComputabilityBridge.literalPR (Nat.Primrec'.prim_iff.mpr h)
  refine ⟨p,fun n=>?_⟩
  exact hp (cons n Fin.elim0)

noncomputable def rawProofCheck (e : L2.Form) :
    Capability.Realization.RawProofCheck (calculus e) (proofCodec e) (judgmentCodec e) abi pairDecode := by
  let p := Classical.choose (literalChecker e)
  have hp := Classical.choose_spec (literalChecker e)
  refine ⟨serial p,OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive.check_serial p,?_ ,?_⟩
  · intro n
    rw [denote_serial,hp]
    unfold numericalTest
    cases checkedPair e (unpair n).1 (unpair n).2 <;> simp
  · intro n
    rw [denote_serial,hp]
    unfold numericalTest
    simp only [pairDecode,Aperture.Batch.decodeFast_eq,Option.some.injEq]
    constructor
    · intro h
      have ht : checkedPair e (unpair n).1 (unpair n).2=true := by
        cases eq : checkedPair e (unpair n).1 (unpair n).2
        · simp [eq] at h
        · rfl
      exact ⟨(unpair n).1,(unpair n).2,Prod.eta _ ▸ rfl,(checkedPair_exact e _ _).mp ht⟩
    · rintro ⟨p,j,ep,h⟩
      have ht := (checkedPair_exact e p j).mpr h
      have h1 : (unpair n).1=p := congrArg Prod.fst ep
      have h2 : (unpair n).2=j := congrArg Prod.snd ep
      simp [h1,h2,ht]

#print axioms checkedPair_exact
#print axioms numericalTest_prim
#print axioms literalChecker
#print axioms rawProofCheck
end OrdinalAnalysisAdaptersACA0Fixed
