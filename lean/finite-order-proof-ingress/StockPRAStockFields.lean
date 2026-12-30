import OriginalSeedRecoder.Arithmetic.PRALoop
import SourceProofTransport.Indexed.StockIndexedUnifiedPRArithmetic
import StockPRAPairRaw

/-! The actual finite Stock word fields in arbitrary PRA models.
The case selector reads fixed projected fields and not an external AST. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockWordFields
open Bridge Code
open StockPairRaw (head_zero tail_zero)
open StockIndexedUnifiedPRScaffold (headPR tailPR dropPR lookupPR valuePR)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRPaint (pushPR)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M] {k : Nat}

theorem const_model (i : Nat) (g : Fin k → M) : eval (StockIndexedUnifiedPRPaintThin.constant i) g = lit i := by
  induction i <;> simp_all only [StockIndexedUnifiedPRPaintThin.constant,lit,Equations.zero,incE]

theorem push_model (x y : PR k) (g : Fin k → M) :
    eval (pushPR x y) g = consN (eval x g) (eval y g) := by
  rw [pushPR,incE,pairE,consN]

theorem tail_model (w : M) : at1 tailPR w = tail w := by
  unfold at1 tailPR
  rw [chooseE,Equations.proj,Equations.zero,oneE,oneE,Equations.proj]
  change cond w Z (tail w) = tail w
  by_cases z : w = Z
  · rw [z,condZ,tail_zero]
  · rw [condNZ z]

theorem head_model (w : M) : P (at1 headPR w) = head w := by
  unfold at1 headPR
  rw [chooseE,Equations.proj,Equations.zero,incE,oneE,oneE,Equations.proj]
  change P (cond w Z (S (head w))) = head w
  by_cases z : w = Z
  · rw [z,condZ,predZ,head_zero]
  · rw [condNZ z,predS]

def tailN : Nat → M → M
  | 0,w => w
  | i+1,w => tail (tailN i w)

def nth (w : M) (i : Nat) : M := head (tailN i w)

theorem drop_model (i : Nat) (w : M) : run tailPR (lit i) w = tailN i w := by
  induction i with
  | zero => exact runZ _ _
  | succ i ih =>
    change run tailPR (S (lit i)) w = _
    rw [runS,tail_model,ih]
    rfl

theorem field_model (x : PR k) (i : Nat) (g : Fin k → M) :
    eval (field x i) g = nth (eval x g) i := by
  unfold field valuePR
  rw [oneE,twoE,const_model]
  change P (at2 lookupPR (lit i) (eval x g)) = _
  unfold lookupPR at2
  rw [oneE,twoE,Equations.proj,Equations.proj]
  change P (at1 headPR (run tailPR (lit i) (eval x g))) = _
  rw [head_model,drop_model]
  rfl

theorem match_model (x : PR k) (i : Nat) (y n : PR k) (g : Fin k → M) :
    eval (matchTag x i y n) g = if nth (eval x g) 0 = lit i then eval y g else eval n g := by
  classical
  unfold matchTag
  by_cases h : nth (eval x g) 0 = lit i
  · have eq : eval (field x 0) g = eval (StockIndexedUnifiedPRPaintThin.constant i) g := by rw [field_model,const_model,h]
    rw [eqIfSame _ _ _ _ _ eq,ite_eq_left h]
  · have ne : eval (field x 0) g ≠ eval (StockIndexedUnifiedPRPaintThin.constant i) g := by rw [field_model,const_model]; exact h
    rw [eqIfDiff _ _ _ _ _ ne,ite_eq_right h]

#print axioms field_model
#print axioms match_model
end Aperture.PRA.StockWordFields
