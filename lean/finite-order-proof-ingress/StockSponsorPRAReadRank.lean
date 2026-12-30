import StockSponsorPRARelateCode

/-! Actual canonical READ job headers and their smaller linear rank.
Only the two real read call edges are needed here. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsor.PRA.RelateCodeModel.ReadRank
open Aperture.PRA
open StockSponsor.PRA.Delayed
variable {M : Type} [Ops M] [Model M]

def desc (x y : M) := node2M 0 x y
def link (a b dir C : M) := pairN a (pairN b (pairN (desc a b) (pairN dir C)))
def askJob (s x y C : M) := rawAsk s O (pairN (desc x y) (pairN Z C))
def moveJob (s x y a b dir C : M) := rawMove (desc x y) s O (link a b dir C)

theorem ask_rank (s x y C : M) : at1 rankPR (askJob s x y C) = s ⊕ₚ s :=
  ReadLinear.ask_rank _ _ _

theorem move_rank (s x y a b dir C : M) : at1 rankPR (moveJob s x y a b dir C) = S (s ⊕ₚ s) :=
  ReadLinear.move_rank _ _ _ _

theorem child_turn (s x y a b dir C D : M) :
    at1 rankPR (askJob s a b D) <ₚ at1 rankPR (moveJob s x y a b dir C) :=
  ReadLinear.move_calls_ask _ _ _ _ _

theorem child_rank (s x y a b dir C D : M) :
    at1 rankPR (moveJob s x y a b dir D) <ₚ at1 rankPR (askJob (S s) x y C) :=
  ReadLinear.ask_calls_move _ _ _ _ _

theorem budget (s x y C : M) :
    at1 rankPR (askJob s x y C) ≤ₚ ReadLinear.askLimit s (desc x y) := by
  unfold askJob
  have h := ReadLinear.ask_budget s O (pairN (desc x y) (pairN Z C))
  rw [fstPair] at h
  exact h

#print axioms child_turn
#print axioms child_rank
#print axioms budget
end StockSponsor.PRA.RelateCodeModel.ReadRank
