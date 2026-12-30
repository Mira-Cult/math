import StockLineEndpointQuote
import SourceProofTransport.Source.StockNumberProfileCore
import SourceProofTransport.Source.StockRankPlanQuote

/-! Material part of a fixed selected-resume receipt. With a common
sufficient numeric-field width and four-bit constructor tags, this is
the exact length algebra for the prefix syntax (not a claim that the
complete launch/capture/ordered replay codec is implemented). -/
namespace StockLiteralBitBound
open Z3Source RichGentzen StockQuoteSyntaxSizes StockReceiptFieldBound
open StockLegacyNumericQuote (trees lines lineNodes)
open StockNumberProfileCore (cost)

def lineExpr : Line → List E
  | .hyp x y | .addS x y | .mulS x y => [x,y]
  | .refl x | .addZ x | .mulZ x => [x]
  | .sym d | .succ d => lineExpr d
  | .trans d e | .add d e | .mul d e => lineExpr d++lineExpr e
  | .inj x y d => x::y::lineExpr d

def treeExpr : Tree → List E
  | .bot => []
  | .clash x y => [x,y]
  | .clashE d => lineExpr d
  | .impossible x d => x::lineExpr d
  | .notT a p | .notF a p | .fresh _ a _ p => a::treeExpr p
  | .andT a b p | .allT _ a b p | .betaT _ a b p | .betaF _ a b p => a::b::treeExpr p
  | .andF a b p q => a::b::(treeExpr p++treeExpr q)

def treeFields : Tree → Nat
  | .bot | .clash .. | .clashE _ | .impossible .. => 0
  | .notT _ p | .notF _ p | .andT _ _ p => treeFields p
  | .andF _ _ p q => treeFields p+treeFields q
  | .allT _ _ _ p | .betaT _ _ _ p | .betaF _ _ _ p => 1+treeFields p
  | .fresh _ _ _ p => 2+treeFields p

theorem lineExprCount (d : Line) : (lineExpr d).length ≤ 2*lineNodes d := by
  induction d <;> simp only [lineExpr,lineNodes,List.length_cons,List.length_nil,List.length_append] at * <;> omega

theorem treeExprCount (t : Tree) : (treeExpr t).length ≤ 2*(trees t+lines t) := by
  induction t <;> simp only [treeExpr,trees,lines,List.length_cons,List.length_nil,List.length_append] at *
  case clashE d => have h := lineExprCount d; omega
  case impossible x d => have h := lineExprCount d; omega
  all_goals omega

theorem fieldCount (t : Tree) : treeFields t ≤ 2*trees t := by
  induction t <;> simp only [treeFields,trees] at * <;> omega

def materialBits (fieldWidth : Nat) (t : Tree) : Nat :=
  4*cost t+fieldWidth*treeFields t+((treeExpr t).map (fieldCodeBits 4 fieldWidth)).sum

theorem uniform (t : Tree) (m w : Nat)
    (hx : ∀ a ∈ treeExpr t, units a ≤ m) :
    materialBits w t ≤ (4+2*w+2*((4+2*w)*m))*cost t := by
  have each : ∀ a ∈ (treeExpr t).map (fieldCodeBits 4 w), a ≤ (4+2*w)*m := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    exact Nat.le_trans (fieldCodeBudget 4 w e) (Nat.mul_le_mul_left _ (hx e he))
  have est := StockRankPlanQuote.sum_le_length each
  rw [List.length_map] at est
  have exprEst : ((treeExpr t).map (fieldCodeBits 4 w)).sum ≤
      2*((4+2*w)*m)*cost t := by
    have b : (treeExpr t).length ≤ 2*cost t := treeExprCount t
    have c := Nat.le_trans est (Nat.mul_le_mul_right ((4+2*w)*m) b)
    simpa only [Nat.mul_assoc,Nat.mul_comm (cost t) ((4+2*w)*m)] using c
  have f : treeFields t ≤ 2*cost t := by
    have b := fieldCount t
    unfold cost
    omega
  have h : w*treeFields t ≤ (2*w)*cost t := calc
    _ ≤ w*(2*cost t) := Nat.mul_le_mul_left w f
    _ = _ := by rw [← Nat.mul_assoc,Nat.mul_comm w 2]
  unfold materialBits
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add_left h _) exprEst

#print axioms uniform
end StockLiteralBitBound
