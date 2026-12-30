import StockReceiptFieldBound
import SourceProofTransport.Source.StockLegacyNumericQuote

/-! Bounds the expanded literal arithmetic endpoints inspected by the
actual audit, rather than treating a Line node as a unit bit string. -/
namespace StockLineEndpointQuote
open Z3Source RichGentzen StockQuoteSyntaxSizes
open StockLegacyNumericQuote (lineNodes)

def writtenMax : Line → Nat
  | .hyp a b | .addS a b | .mulS a b => max (units a) (units b)
  | .refl a | .addZ a | .mulZ a => units a
  | .sym d | .succ d => writtenMax d
  | .trans d e | .add d e | .mul d e => max (writtenMax d) (writtenMax e)
  | .inj a b d => max (max (units a) (units b)) (writtenMax d)

def endsSize (d : Line) : Nat := units d.ends.1+units d.ends.2

theorem bound (d : Line) (m : Nat) (h : writtenMax d ≤ m) :
    endsSize d ≤ (6*m+8)*lineNodes d := by
  induction d with
  | hyp a b | addS a b | mulS a b =>
    simp only [writtenMax] at h
    obtain ⟨aOK,bOK⟩ := Nat.max_le.mp h
    simp only [endsSize,Line.ends,units,lineNodes,Nat.mul_one]
    omega
  | refl a | addZ a | mulZ a =>
    simp only [writtenMax] at h
    simp only [endsSize,Line.ends,units,lineNodes,Nat.mul_one]
    omega
  | inj a b d _ =>
    simp only [writtenMax] at h
    obtain ⟨aOK,bOK⟩ := Nat.max_le.mp (Nat.max_le.mp h).1
    simp only [endsSize,Line.ends,lineNodes,Nat.mul_add,Nat.mul_one]
    omega
  | sym d ih | succ d ih =>
    simp only [writtenMax] at h
    have H := ih h
    simp only [endsSize,Line.ends,units,lineNodes,Nat.mul_add,Nat.mul_one] at *
    omega
  | trans d e il ir | add d e il ir | mul d e il ir =>
    simp only [writtenMax] at h
    obtain ⟨a,b⟩ := Nat.max_le.mp h
    have l := il a
    have r := ir b
    simp only [endsSize,Line.ends,units,lineNodes,Nat.mul_add,Nat.mul_one] at *
    omega

#print axioms bound
end StockLineEndpointQuote
