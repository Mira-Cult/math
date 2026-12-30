import StockModelCompilerOne
import StockModelCutCompilerInduction

/-! Actual two-child script for Cut, ImpL, AndR and OrL. The second address
comes from the old authored word; its continuation captures the real first
response separately. Every abstract result is actual historical byte output. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCompilerTwo
open Bridge Code
open StockSponsor.Static (Branch join tick)
open StockSponsor.Static.Rules
open StockModelOriginalCutSelect (cutTable actual_table)
open StockModelOriginalCompiler (network quota)
open StockModelStaticDispatch (label chosen_entry chosen_call chosen_return)
open StockModelStaticJoin (leftPC rightPC first_calls first_done second_calls second_done)
open StockModelStaticPlanTick (launch)
open StockModelCutTurnShape (ask pureSend ask_pends)
open StockModelCutSecondCall (responseRaw mapped_return pure_return)
open StockModelCutFirstCall (src)
open StockModelCompilerOne (rawEntry entry)
open StockModelCompilerChild (fetched firstReturn prog seed)
variable {M : Type} [Ops M] [Model M]

def binaryTag (j : Nat) : Prop := j = 8 ∨ j = 11 ∨ j = 15 ∨ j = 16

def warm (key : PR 1) : PR 1 := pair (constant 0) (pair src (inc key))
def launchR (key : PR 1) : PR 1 := pair (constant 0) (pair src (one (warm key) (one first src)))
def rawTurn (l r finish : PR 1) : PR 1 :=
  join (join ask (responseRaw l) pureSend) (launchR r)
    (join (join ask (responseRaw r) pureSend) finish pureSend)

def Two (b : Branch) : Prop := ∃ l r finish : PR 1, b.entry = rawEntry l ∧ b.turn = rawTurn l r finish

set_option maxHeartbeats 3000000 in
theorem actual (j : Nat) (h : binaryTag j) : ∃ b : Branch, cutTable[j]? = some b ∧ Two b := by
  unfold binaryTag at h
  rcases h with e|e|e|e <;> subst j <;> exact ⟨_,rfl,_,_,_,rfl,rfl⟩

theorem warm_at (key : PR 1) (w : M) : at1 (warm key) w = leftPC w (S (at1 key w)) := by
  let v := push w Fin.elim0
  have v0 : v 0 = w := rfl
  change eval (warm key) v = _
  unfold warm src
  simp only [pairE,incE,constE,Equations.proj,v0,StockSponsor.PRA.lit_zero]
  rfl
theorem launch_at (key : PR 1) (w v : M) :
    at1 (launchR key) (pairN w v) = leftPC (pairN w v) (leftPC w (S (at1 key w))) := by
  let a := push (pairN w v) Fin.elim0
  have t : a 0 = pairN w v := rfl
  change eval (launchR key) a = _
  unfold launchR src
  simp only [pairE,oneE,constE,Equations.proj,t,fE,fstPair,StockSponsor.PRA.lit_zero,warm_at]
  rfl

theorem first (l r z : PR 1) (w : M) :
    at1 (rawTurn l r z) (pairN (at1 (rawEntry l) w) Z) =
      pairN (S (at1 l w)) (leftPC w (leftPC w Z)) := by
  rw [StockModelCompilerOne.entry,rawTurn]
  exact first_calls _ _ _ _ _ _ _ _ (first_calls _ _ _ _ _ _ _ _ (ask_pends _ _))

def keepR (l : PR 1) (w reply : M) :=
  rightPC (leftPC (pairN w (at1 (responseRaw l) (pairN w reply))) (leftPC w Z))

theorem second (l r z : PR 1) (w reply : M) :
    at1 (rawTurn l r z) (pairN (leftPC w (leftPC w Z)) reply) =
      pairN (S (at1 r w)) (keepR l w reply) := by
  rw [rawTurn,first_done _ _ _ _ _ _ _ (mapped_return _ _ _),launch_at]
  exact second_calls _ _ _ _ _ _ _ (first_calls _ _ _ _ _ _ _ _ (first_calls _ _ _ _ _ _ _ _
    (ask_pends _ _)))

theorem last (l r z : PR 1) (w a b : M) :
    let x := at1 (responseRaw l) (pairN w a)
    let y := at1 (responseRaw r) (pairN w b)
    at1 (rawTurn l r z) (pairN (keepR l w a) b) = pairN Z (at1 z (pairN (pairN w x) y)) := by
  dsimp only
  unfold keepR rawTurn
  exact second_done _ _ _ _ _ _ ((first_done _ _ _ _ _ _ _ (mapped_return _ _ _)).trans
    (second_done _ _ _ _ _ _ (pure_return _ _)))

theorem result_from (w : M) (j : Nat) (tag : at1 StockSponsor.Static.Rules.opcode w = lit j)
    (b : Branch) (selection : cutTable[j]? = some b) (l r z : PR 1)
    (start : b.entry = rawEntry l) (resume : b.turn = rawTurn l r z)
    (smL : S (F (at1 l w)) ≤ₚ F w) (smR : S (F (at1 r w)) ≤ₚ F w)
    (okL : F (fetched (at1 l w)) = Z) (okR : F (fetched (at1 r w)) = Z) :
    let a := at1 StockSponsor.Static.planPR (at1 l w)
    let b := at1 StockSponsor.Static.planPR (at1 r w)
    let l' := at1 (responseRaw l) (pairN w a)
    let r' := at1 (responseRaw r) (pairN w b)
    fetched w = pairN Z (at1 z (pairN (pairN w l') r')) := by
  intro A B L R
  let x := at1 l w
  let y := at1 r w
  let lx := label j (leftPC w (leftPC w Z))
  let ry := label j (keepR l w A)
  let out := at1 z (pairN (pairN w L) R)
  have e0 : at1 network.entry w = label j (at1 b.entry w) := by
    change at1 StockSponsor.Static.Rules.table.entry w = _
    rw [actual_table]
    exact chosen_entry cutTable j _ b w tag selection
  have f : at1 network.turn (pairN (at1 network.entry w) Z) = pairN (S x) lx := by
    rw [e0]
    change at1 StockSponsor.Static.Rules.table.turn _ = _
    rw [actual_table]
    apply chosen_call cutTable j _ b _ _ _ _ selection
    rw [start,resume]
    exact first _ _ _ _
  have s : at1 network.turn (pairN lx A) = pairN (S y) ry := by
    change at1 StockSponsor.Static.Rules.table.turn _ = _
    rw [actual_table]
    apply chosen_call cutTable j _ b _ _ _ _ selection
    rw [resume]
    exact second _ _ _ _ _
  have t : at1 network.turn (pairN ry B) = pairN Z out := by
    change at1 StockSponsor.Static.Rules.table.turn _ = _
    rw [actual_table]
    apply chosen_return cutTable j _ b _ _ _ selection
    rw [resume]
    exact last _ _ _ _ _ _
  have cL := StockModelCompilerChild.exact x okL
  have cR := StockModelCompilerChild.exact y okR
  have room : StockModelStaticBinary.cost (firstReturn x) (firstReturn y) ≤ₚ quota w := by
    unfold quota at cL cR ⊢
    exact StockModelStaticQuota.two_room _ _ _ _ _ _ StockModelCutCompilerInduction.uses_two smL smR cL.1 cR.1
  have run := StockModelStaticBinary.exact network.entry network.turn w Z x y lx ry A B out
    (firstReturn x) (firstReturn y) f (cL.2 _) s (cR.2 _) t
  exact StockModelStaticBinary.padded _ _ _ _ _ _ run room

#print axioms actual
#print axioms result_from
end Aperture.PRA.StockModelCompilerTwo
