import ArithmeticCoding.ProgramDecode
import OrdinalAnalysis.Realization

/-! Canonical numerical interface to the actual serialized PR language,
independent of any ordinal-analysis theory or notation. -/
namespace OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open Aperture.Bridge Aperture.Batch Aperture.Code
open Aperture.Graded.PrimitiveDescent.Index
open OrdinalAnalysis

def abi : NumericABI where
  check := checkPR 1
  denote i n := evalPR 1 i (cons n Fin.elim0)
  pairInput := encodeFast

theorem check_serial (p : PR 1) : abi.check (serial p)=true :=
  Aperture.Graded.PrimitiveDescent.Index.check_serial p

theorem denote_serial (p : PR 1) (n : Nat) :
    abi.denote (serial p) n=unary p n :=
  eval_serial p _

theorem check_fastSerial (p : PR 1) : abi.check (serialFast p)=true := by
  rw [serialFast_eq]
  exact check_serial p

theorem denote_fastSerial (p : PR 1) (n : Nat) :
    abi.denote (serialFast p) n = unary p n := by
  rw [serialFast_eq]
  exact denote_serial p n

def pairDecode : Capability.Realization.PairDecoding abi where
  decode n := some (Aperture.Batch.decodeFast n)
  roundTrip m n := by
    change some (decodeFast (encodeFast m n)) = some (m,n)
    rw [decodeFast_eq,encodeFast_eq,decoded]
  canonical x m n h := by
    have e : decodeFast x = (m,n) := Option.some.inj h
    have hh := decodeFast_inverse x
    rw [e] at hh
    exact (encodeFast_eq m n).trans hh

def naturalEncoding : CodeEncoding Nat where
  encode := id
  decode := some
  decodeEncode _ := rfl
  canonical _ _ h := (Option.some.inj h).symm

#print axioms check_serial
#print axioms denote_serial
#print axioms pairDecode
end OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
