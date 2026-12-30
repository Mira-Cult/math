import StockModelCompilerTwo

/-! Cut and other historical logical branches consume the actual proper
source proof field. Same-scope arms copy exact context and nominal words.
Eigen arms use independently exposed original context/scope transforms;
their particular fresh-roof equations are separate from proof descent. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCompilerArm
open Bridge Code
open StockSponsor.Static (Branch)
open StockSponsor.Static.Rules
open StockModelOriginalCutSelect (cutTable)
open StockModelCompilerOne (unaryTag rawEntry)
open StockModelCompilerTwo (binaryTag)
open StockModelCutFirstCall (src sceneRaw)
open StockModelSourceGrammar (Parsed nth_payload_lower cannot_zero)
open StockWordFields (nth field_model)
open StockIndexedUnifiedPRArithmetic (field)
variable {M : Type} [Ops M] [Model M]

def arg (slot : Nat) (ctx sc : PR 1) : PR 1 :=
  one (pair (field (one (one first src) src) slot) (pair ctx sc)) src
def oldCtx : PR 1 := one first (one sceneRaw src)
def oldScope : PR 1 := one first (one Code.second (one sceneRaw src))
def same (slot : Nat) : PR 1 := arg slot oldCtx oldScope

def unarySlot (j : Nat) : Nat :=
  if j = 4 ∨ j = 5 ∨ j = 9 ∨ j = 10 ∨ j = 12 then 1 else if 19 ≤ j then 4 else 2

def leftSlot (j : Nat) : Nat := if j = 8 then 2 else 1
def rightSlot (j : Nat) : Nat := if j = 8 then 3 else 2

set_option maxHeartbeats 3000000 in
theorem unary_same (j : Nat) (h : unaryTag j) (notAll : j ≠ 20) (notEx : j ≠ 22) :
    ∃ (b : Branch) (finish : PR 1), cutTable[j]? = some b ∧
       b.entry = rawEntry (same (unarySlot j)) ∧
       b.turn = StockModelCompilerOne.rawTurn (same (unarySlot j)) finish := by
  unfold unaryTag at h
  have ts : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 9 ∨ j = 10 ∨ j = 12 ∨
      j = 13 ∨ j = 14 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 21 := by omega
  rcases ts with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> subst j <;> exact ⟨_,_,rfl,rfl,rfl⟩

set_option maxHeartbeats 3000000 in
theorem unary_eigen (j : Nat) (h : j = 20 ∨ j = 22) :
    ∃ (b : Branch) (newCtx newScope finish : PR 1), cutTable[j]? = some b ∧
       b.entry = rawEntry (arg 4 newCtx newScope) ∧
       b.turn = StockModelCompilerOne.rawTurn (arg 4 newCtx newScope) finish := by
  rcases h with e|e <;> subst j <;> exact ⟨_,_,_,_,rfl,rfl,rfl⟩

set_option maxHeartbeats 3000000 in
theorem binary_same (j : Nat) (h : binaryTag j) :
    ∃ (b : Branch) (finish : PR 1), cutTable[j]? = some b ∧
       b.entry = rawEntry (same (leftSlot j)) ∧
       b.turn = StockModelCompilerTwo.rawTurn (same (leftSlot j)) (same (rightSlot j)) finish := by
  unfold binaryTag at h
  rcases h with e|e|e|e <;> subst j <;> exact ⟨_,_,rfl,rfl,rfl⟩

private theorem one_m (p q : PR 1) (w : M) : at1 (one p q) w = at1 p (at1 q w) := by
  unfold at1
  rw [oneE]
  rfl
private theorem pair_m (p q : PR 1) (w : M) : at1 (pair p q) w = pairN (at1 p w) (at1 q w) := by
  unfold at1
  rw [pairE]
private theorem src_m (w : M) : at1 src w = w := by
  unfold at1 src
  rw [Equations.proj]
  rfl
private theorem field_m (a : PR 1) (s : Nat) (w : M) : at1 (field a s) w = nth (at1 a w) s := by
  unfold at1
  rw [field_model]
omit [Model M] in
private theorem tailN_shift (n : Nat) (p : M) :
    StockWordFields.tailN n (tail p) = tail (StockWordFields.tailN n p) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [StockWordFields.tailN,ih]

theorem arg_value (slot : Nat) (ctx sc : PR 1) (p c t : M) :
    let w := pairN p (pairN c t)
    at1 (arg slot ctx sc) w = pairN (nth p slot) (pairN (at1 ctx w) (at1 sc w)) := by
  dsimp only
  simp only [arg,one_m,pair_m,field_m,src_m,fE,fstPair]

theorem same_value (slot : Nat) (p c t : M) :
    at1 (same slot) (pairN p (pairN c t)) = pairN (nth p slot) (pairN c t) := by
  rw [same,arg_value]
  simp only [oldCtx,oldScope,sceneRaw,one_m,pair_m,src_m,fE,gE,fstPair,sndPair]

theorem earlier (slot : Nat) (nonRoot : 0 < slot) (ctx sc : PR 1) (p c t : M)
    (parsed : Parsed .proof p) :
    S (F (at1 (arg slot ctx sc) (pairN p (pairN c t)))) ≤ₚ F (pairN p (pairN c t)) := by
  rw [arg_value,fstPair,fstPair]
  cases slot with
  | zero => omega
  | succ n =>
    have nn : p ≠ Z := fun e => cannot_zero (e ▸ parsed)
    have pq := nth_payload_lower (head p) (tail p) n
    rw [StockPairRaw.cons_eta p nn] at pq
    have eq : nth p (n + 1) = nth (tail p) n := by
      change head (tail (StockWordFields.tailN n p)) = head (StockWordFields.tailN n (tail p))
      rw [tailN_shift]
    rw [eq]
    exact pq

#print axioms unary_same
#print axioms unary_eigen
#print axioms binary_same
#print axioms same_value
#print axioms earlier
end Aperture.PRA.StockModelCompilerArm
