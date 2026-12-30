import StockModelCompilerZero
import StockModelCutCompilerInduction

/-! Syntax exact one-child script of all historical source unary heads.
The children and mapper are the actual PR branch's words, not semantic
placeholders: for each finite head they are exposed by kernel reduction
of the already implemented authored compiler. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCompilerOne
open Bridge Code
open StockSponsor.Static (Branch join tick)
open StockSponsor.Static.Rules
open StockModelOriginalCutSelect (cutTable actual_table)
open StockModelOriginalCompiler (network quota)
open StockModelStaticDispatch (label chosen_entry chosen_call chosen_return)
open StockModelStaticJoin (leftPC rightPC first_calls first_done second_done)
open StockModelStaticPlanTick (launch called returned idle)
open StockModelCutTurnShape (ask pureSend ask_pends)
open StockModelCutSecondCall (responseRaw mapped_return pure_return)
open StockModelCutFirstCall (src)
open StockModelCompilerChild (fetched firstReturn prog seed)
variable {M : Type} [Ops M] [Model M]

def unaryTag (j : Nat) : Prop :=
  (2 ≤ j ∧ j ≤ 7) ∨ j = 9 ∨ j = 10 ∨ (12 ≤ j ∧ j ≤ 14) ∨ (17 ≤ j ∧ j ≤ 22)

def rawEntry (key : PR 1) : PR 1 :=
  pair (constant 0) (pair src (pair (constant 0) (pair src (inc key))))

def rawTurn (key finish : PR 1) : PR 1 :=
  join (join ask (responseRaw key) pureSend) finish pureSend

def One (b : Branch) : Prop := ∃ key finish : PR 1, b.entry = rawEntry key ∧ b.turn = rawTurn key finish

set_option maxHeartbeats 3000000 in
theorem actual (j : Nat) (h : unaryTag j) : ∃ b : Branch, cutTable[j]? = some b ∧ One b := by
  unfold unaryTag at h
  have tags : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 9 ∨ j = 10 ∨ j = 12 ∨
      j = 13 ∨ j = 14 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 := by omega
  rcases tags with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z
  all_goals subst j
  all_goals exact ⟨_,rfl,_,_,rfl,rfl⟩

theorem entry (key : PR 1) (w : M) :
    at1 (rawEntry key) w = leftPC w (leftPC w (S (at1 key w))) := by
  let v := push w Fin.elim0
  have v0 : v 0 = w := rfl
  change eval (rawEntry key) v = _
  unfold rawEntry src
  simp only [pairE,incE,constE,Equations.proj,v0,StockSponsor.PRA.lit_zero]
  rfl

theorem call (key finish : PR 1) (w : M) :
    at1 (rawTurn key finish) (pairN (at1 (rawEntry key) w) Z) =
      pairN (S (at1 key w)) (leftPC w (leftPC w Z)) := by
  rw [rawTurn,entry]
  exact first_calls _ _ _ _ _ _ _ _ (first_calls _ _ _ _ _ _ _ _ (ask_pends _ _))

theorem finish (key finish : PR 1) (w reply : M) :
    at1 (rawTurn key finish) (pairN (leftPC w (leftPC w Z)) reply) =
      pairN Z (at1 finish (pairN w (at1 (responseRaw key) (pairN w reply)))) := by
  rw [rawTurn,first_done _ _ _ _ _ _ _ (mapped_return _ _ _)]
  exact second_done _ _ _ _ _ _ (pure_return _ _)

theorem cost_room (parent child n : M) (b : Nat) (hb : 2 ≤ b) (low : S child ≤ₚ parent)
    (sub : n ≤ₚ at1 (StockSponsor.Static.period b) (S child)) :
    S (n ⊕ₚ O) ≤ₚ at1 (StockSponsor.Static.period b) (S parent) := by
  have h := StockModelStaticQuota.two_room parent child child n Z b hb low low sub (leZ _)
  apply leTrans _ h
  unfold StockModelStaticBinary.cost
  apply leSucc
  rw [addZero]
  exact leAddLeft _ (leStep _)

theorem result_from (w : M) (j : Nat) (tag : at1 StockSponsor.Static.Rules.opcode w = lit j)
    (b : Branch) (selection : cutTable[j]? = some b) (key finish : PR 1)
    (start : b.entry = rawEntry key) (resume : b.turn = rawTurn key finish)
    (smaller : S (F (at1 key w)) ≤ₚ F w) (lower : F (fetched (at1 key w)) = Z) :
    fetched w = pairN Z (at1 finish (pairN w
      (at1 (responseRaw key) (pairN w (at1 StockSponsor.Static.planPR (at1 key w)))))) := by
  let x := at1 key w
  let pc := label j (leftPC w (leftPC w Z))
  let out := at1 finish (pairN w (at1 (responseRaw key)
    (pairN w (at1 StockSponsor.Static.planPR x))))
  have e0 : at1 network.entry w = label j (at1 b.entry w) := by
    change at1 StockSponsor.Static.Rules.table.entry w = _
    rw [actual_table]
    exact chosen_entry cutTable j _ b w tag selection
  have rawCall : at1 b.turn (pairN (at1 b.entry w) Z) =
      pairN (S x) (leftPC w (leftPC w Z)) := by
    rw [start,resume]; exact call _ _ _
  have childCall : at1 network.turn (pairN (at1 network.entry w) Z) = pairN (S x) pc := by
    rw [e0]
    change at1 StockSponsor.Static.Rules.table.turn _ = _
    rw [actual_table]
    exact chosen_call cutTable j _ b _ _ _ _ selection rawCall
  have r0 : at1 b.turn (pairN (leftPC w (leftPC w Z)) (at1 StockSponsor.Static.planPR x)) = pairN Z out := by
    rw [resume]; exact StockModelCompilerOne.finish _ _ _ _
  have childDone : at1 network.turn (pairN pc (at1 StockSponsor.Static.planPR x)) = pairN Z out := by
    change at1 StockSponsor.Static.Rules.table.turn _ = _
    rw [actual_table]
    exact chosen_return cutTable j _ b _ _ _ selection r0
  have child := StockModelCompilerChild.exact x lower
  have t1 : at1 prog (seed w) = launch network.entry x (consN pc Z) :=
    called _ _ _ _ _ _ _ childCall
  have t2 : at1 prog (pairN (consN pc Z) (at1 StockSponsor.Static.planPR x)) = pairN Z out :=
    returned _ _ _ _ _ _ childDone
  have step (n s : M) : run prog (S n) s = run prog n (at1 prog s) := by
    have he : O ⊕ₚ n = S n := by rw [O,addSucc,addZero]
    rw [← he,runPlus,O,runS,runZ]
  have rr : run prog (S (firstReturn x ⊕ₚ O)) (seed w) = pairN Z out := by
    rw [step,t1,runPlus,child.2 (consN pc Z),O,runS,runZ,t2]
  have room : S (firstReturn x ⊕ₚ O) ≤ₚ quota w :=
    cost_room _ _ _ _ StockModelCutCompilerInduction.uses_two smaller child.1
  exact Aperture.PRA.pad rr (idle _ _ _) room

#print axioms actual
#print axioms result_from
end Aperture.PRA.StockModelCompilerOne
