import StockSponsorStack
import StockPRAWorkWeight
import StockPRABoundedFold
import StockPRAStockFields

/-! Concrete substitution work-score opcode. The environment/output
stack contributes no weight. Unknown non-assembly tags use exactly the
Stack.act binding case's weight rather than being silently ignored. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockStackScore
open Bridge Code
open StockWordFields (tail_model const_model match_model field_model push_model)
open StockPairRaw (cons_eta head_zero tail_zero mass_strict)
open StockBoundedFold (out out_cons)
open StockWorkWeight (job afterBind twice)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRPaintThin (node2 node3)
open StockIndexedUnifiedPRPaint (pushPR)
variable {M : Type} [Ops M] [Model M] {k : Nat}

attribute [local instance] Classical.propDecidable

def node1 (tag : Nat) (x : PR k) : PR k :=
  StockIndexedUnifiedPRArithmetic.unary tag x

def single (tag : Nat) : M := consN (lit tag) Z
def withOne (tag : Nat) (x : M) : M := consN (lit tag) (consN x Z)
def withTwo (tag : Nat) (x y : M) : M := consN (lit tag) (consN x (consN y Z))
def work (x g : M) : M := withTwo 0 x g

theorem node1_model (t : Nat) (x : PR k) (v : Fin k → M) :
    eval (node1 t x) v = withOne t (eval x v) := by
  rw [node1,StockIndexedUnifiedPRArithmetic.unary,push_model,push_model,const_model,Equations.zero]
  rfl

theorem node2_model (t : Nat) (x y : PR k) (v : Fin k → M) :
    eval (node2 t x y) v = withTwo t (eval x v) (eval y v) := by
  rw [node2,StockIndexedUnifiedPRPaintThin.vector2,push_model,push_model,push_model,const_model,
    Equations.zero]
  rfl

theorem node3_model (t : Nat) (x y z : PR k) (v : Fin k → M) :
    eval (node3 t x y z) v =
      consN (lit t) (consN (eval x v) (consN (eval y v) (consN (eval z v) Z))) := by
  rw [node3,StockIndexedUnifiedPRPaintThin.vector3,StockIndexedUnifiedPRPaintThin.vector2,
    push_model,push_model,push_model,push_model,const_model,Equations.zero]

def jPR {n : Nat} (x : PR n) : PR n := chooseZero x (inc .zero) (add x x)

theorem j_eval (x : PR k) (v : Fin k → M) : eval (jPR x) v = job (eval x v) := by
  rw [jPR,chooseE,incE,Equations.zero,addE]
  rfl

def scorePR : PR 1 :=
  let w := PR.proj 0
  let j := jPR (field w 1)
  let o := inc .zero
  matchTag w 0 j (matchTag w 1 o (matchTag w 2 o (matchTag w 3 o
    (matchTag w 4 o (matchTag w 5 o (matchTag w 6 o (inc j)))))))

noncomputable def score (w : M) : M :=
  let t := StockWordFields.nth w 0
  if t=lit 0 then job (StockWordFields.nth w 1)
  else if t=lit 1 then O
  else if t=lit 2 then O
  else if t=lit 3 then O
  else if t=lit 4 then O
  else if t=lit 5 then O
  else if t=lit 6 then O
  else afterBind (StockWordFields.nth w 1)

theorem score_exact (w : M) : at1 scorePR w = score w := by
  unfold at1 scorePR score
  simp only [match_model,field_model,j_eval,incE,Equations.zero,Equations.proj,afterBind,O]
  rfl

theorem score_job (x g : M) : score (work x g) = job x := by
  simp [score,work,withTwo,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]

theorem score_least (w : M) : O ≤ₚ score w := by
  unfold score
  dsimp only
  split
  · exact StockWorkWeight.weight_positive _
  repeat' first
    | split
    | solve | exact leR _
  exact leTrans (StockWorkWeight.weight_positive _) (leStep _)

theorem forkMass (w : M) (t : Nat) (h : StockWordFields.nth w 0 = lit (t+2)) :
    S (S (StockWordFields.nth w 1 ⊕ₚ StockWordFields.nth w 2)) ≤ₚ w := by
  have nz : w ≠ Z := by
    intro z
    rw [z] at h
    change head Z = S (lit (t+1)) at h
    rw [head_zero] at h
    exact Equations.nz _ h.symm
  have b := mass_strict 3 w nz
  unfold StockWordFields.nth StockWordFields.tailN at h ⊢
  simp only [StockPairRaw.mass,addZ] at b
  rw [h,lit,lit,addSucc,addSucc] at b
  let z := head (tail w) ⊕ₚ head (tail (tail w))
  have e : S (S z) ≤ₚ S (S (lit t ⊕ₚ z)) := leSucc (leSucc (leParts' _ _))
  exact leTrans (leTrans e (leStep _)) b

theorem forkMassTail (w : M) (t : Nat) (h : StockWordFields.nth w 0 = lit (t+2)) :
    S (S (StockWordFields.nth w 2 ⊕ₚ StockWordFields.nth w 3)) ≤ₚ w := by
  have nz : w ≠ Z := by
    intro z
    rw [z] at h
    change head Z = S (lit (t+1)) at h
    rw [head_zero] at h
    exact Equations.nz _ h.symm
  have b := mass_strict 4 w nz
  unfold StockWordFields.nth StockWordFields.tailN at h ⊢
  simp only [StockPairRaw.mass,addZ] at b
  rw [h,lit,lit,addSucc,addSucc] at b
  let z := head (tail (tail w)) ⊕ₚ head (tail (tail (tail w)))
  let u := head (tail w) ⊕ₚ z
  have e : z ≤ₚ lit t ⊕ₚ u := leTrans (leParts' _ _) (leParts' _ _)
  exact leTrans (leTrans (leSucc (leSucc e)) (leStep _)) b

#print axioms score_exact
#print axioms forkMass
end Aperture.PRA.StockStackScore
