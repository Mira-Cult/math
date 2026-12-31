import NativeCertificateSearch
import ArithmeticCoding.ProgramDecode

/-! Executable consumer of numeric reader compiler input packages. -/
namespace NativeQuery.ExactReaderPackage
open Aperture Aperture.Bridge Aperture.Graded.PrimitiveDescent.Index
open NativeCertificateSearch
open NativeQuery.NativeChronologicalOracle
open NativeLongAsk.FinitePlan.Numeric.HistoricalCodec
open Z3Source

abbrev Package := Nat × Nat × Nat

def compilePackage (s : Package) : Option Nat :=
  match decodePR 2 s.2.1 with
  | none => none
  | some p =>
    if h : Accepts s.1 p s.2.2 then
      some (tCode (proofReader ⟨p,decodedProof s.2.2,h⟩).term)
    else none

theorem compilePackageExact {k : Nat} {p : PR 2} {j : Nat} (h : Accepts k p j) :
    compilePackage (k,serial p,j)=some (tCode (proofReader ⟨p,decodedProof j,h⟩).term) := by
  unfold compilePackage
  rw [decode_serial]
  simp only [dite_eq_left h]


#print axioms compilePackageExact
end NativeQuery.ExactReaderPackage
