import SourceProofTransport.Lazy.StockLazyUnifiedAdminPlay

set_option warningAsError true

namespace StockLazyUnifiedAdminDebt
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockIndexedCutTree.Full (ILine)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockArithmeticTerminal (badRoof noTree)

universe u
variable {Code : Frame → Type u} {k : Nat} {C : Frame}

def enters : Cmd Code k C → Prop
  | .exec _ _ => True
  | _ => False

def Pays (old : Nat) : Action Code k C → Prop
  | .go q => enters q ∨ command q < old
  | .andF _ _ _ _ _ p q => command p < old ∧ command q < old
  | _ => False

theorem regionPays {old : Nat} {a : Action Code k C} (r : Region old a) : Pays old a := by
  cases r with
  | peel _ _ _ less => exact Or.inr less
  | enters _ _ => exact Or.inl True.intro
  | arithmetic _ _ less => exact Or.inr less
  | branch _ p q lp lq =>
    exact ⟨by simpa only [command,play,cellLift,cell,Nat.add_zero] using lp,
      by simpa only [command,play,cellLift,cell,Nat.add_zero] using lq⟩

theorem paidPlay {a b : E} {n : Nat} (ops : ScopeOps Code k)
    (p : Cell Code k C (pos a)) (q : Cell Code k C (neg b))
    (z : StockReadyMath.Zig StockReadyMath.rootBeta a b n) (h : badRoof (bracket C) = true) :
    Pays (command (.play p q z)) (playStep ops p q z) :=
  regionPays (playPriced ops p q z h)

theorem paidArith {F : Frame} {a b : E} (d : ILine k F a b)
    (g : Env Code k C F) (j : Kont Code k C a b) :
    Pays (command (.arith d g j)) (arithStep d g j) := by
  cases d <;> apply Or.inr
  case hyp =>
    simp only [command,play,line,cell,exactRead]
    omega
  all_goals simp only [command,line,kont]; omega

theorem paidReturn {a b : E} (d : ILine k C a b) (j : Kont Code k C a b)
    (h : badRoof (bracket C) = true) : Pays (command (.retLine d j)) (retLineStep d j) := by
  cases j
  case refute x =>
    have chk : (Tree.impossible x d.erase).check k (bracket C) = true := by
      simp [Tree.check,d.erase_check]
    exact False.elim (noTree (.impossible x d.erase) h chk)
  all_goals
    apply Or.inr
    simp only [command,play,kont,cell]
    omega

#print axioms paidPlay
#print axioms paidArith
#print axioms paidReturn
end StockLazyUnifiedAdminDebt
