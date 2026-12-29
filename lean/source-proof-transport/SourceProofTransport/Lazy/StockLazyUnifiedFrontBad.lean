import SourceProofTransport.Lazy.StockLazyUnifiedFront
import SourceProofTransport.Source.StockPreparedReady

set_option warningAsError true

namespace StockLazyUnifiedPlay
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockLazyUnifiedCell StockLazyUnifiedCommand
open StockArithmeticTerminal (bad badRoof badPositive badNegative badCons noTree)

universe u
variable {Code : Frame → Type u}

def Action.badSuccessor {k : Nat} {C : Frame} (a : Action Code k C)
    (old : badRoof (bracket C) = true) :
    Σ D : Frame, {_j : Cmd Code k D // badRoof (bracket D) = true} := by
  cases a with
  | go j => exact ⟨C,⟨j,old⟩⟩
  | andF x y l r focus left right =>
      if h : bad y = true then
        exact ⟨⟨r,neg y⟩::C,⟨right,badCons old h⟩⟩
      else
        have choice : (bad x || bad y) = true := badNegative old focus.mem
        have hx : bad x = true := by
          rcases Bool.or_eq_true_iff.mp choice with p | q
          · exact p
          · exact False.elim (h q)
        exact ⟨⟨l,neg x⟩::C,⟨left,badCons old hx⟩⟩
  | andT _ _ _ _ r _ => exact False.elim (badPositive old _ r.mem)
  | fresh s f _ _ r _ _ =>
      have impossible : bad (E.all s f) = true := badNegative old r.mem
      cases impossible
  | betaT _ _ _ _ r _ => exact False.elim (badPositive old _ r.mem)
  | betaF s f t _ r _ =>
      have impossible : bad (E.ap (E.abs s f) t) = true := badNegative old r.mem
      cases impossible
  | notT _ _ r _ => exact False.elim (badPositive old _ r.mem)
  | notF f _ r _ =>
      have impossible : bad (E.neg f) = true := badNegative old r.mem
      cases impossible
  | allT _ _ _ _ r _ _ => exact False.elim (badPositive old _ r.mem)
  | done t h => exact False.elim (noTree t old h)
  | identity r _ => exact False.elim (badPositive old _ r.mem)


def pictureBad {k : Nat} (f : Picture Code k)
    (w : Σ D : Frame, {_j : Cmd Code k D // badRoof (bracket D) = true}) : StockReadyAll.BadState k :=
  ⟨w.1,⟨w.2.1.picture f,w.2.2⟩⟩

theorem badSuccessorPicture {k : Nat} {C : Frame} (p : Action Code k C)
    (h : badRoof (bracket C) = true) (f : Picture Code k) :
    pictureBad f (p.badSuccessor h) = (p.picture f).badSuccessor h := by
  cases p with
  | go => rfl
  | andF a b l r h0 L K =>
      simp only [Action.badSuccessor,Action.picture,StockReadyAll.Action.badSuccessor]
      by_cases e : bad b = true
      · erw [dite_eq_left e,dite_eq_left e]
        rfl
      · erw [dite_eq_right e,dite_eq_right e]
        rfl
  | andT _ _ _ _ r _ => exact False.elim (badPositive h _ r.mem)
  | fresh s f _ _ r _ _ =>
      have impossible : bad (E.all s f) = true := badNegative h r.mem
      cases impossible
  | betaT _ _ _ _ r _ => exact False.elim (badPositive h _ r.mem)
  | betaF s f t _ r _ =>
      have impossible : bad (E.ap (E.abs s f) t) = true := badNegative h r.mem
      cases impossible
  | notT _ _ r _ => exact False.elim (badPositive h _ r.mem)
  | notF f _ r _ =>
      have impossible : bad (E.neg f) = true := badNegative h r.mem
      cases impossible
  | allT _ _ _ _ r _ _ => exact False.elim (badPositive h _ r.mem)
  | done t audit => exact False.elim (noTree t h audit)
  | identity r _ => exact False.elim (badPositive h _ r.mem)

end StockLazyUnifiedPlay
namespace StockLazyUnifiedFront
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root Kit)
open StockLazyUnifiedCell StockLazyUnifiedCommand
open StockArithmeticTerminal (badRoof)

inductive BadResult (R : Root) (k : Nat) (C : Frame) where
  | step (D : Frame) : Cmd (Code R k) k D → badRoof (bracket D) = true → BadResult R k C
  | pending : Pending R k C → BadResult R k C
  | guard {F D : Frame} : Guard R k F → Mount k F D → Env (Code R k) k C D → BadResult R k C
  | planError {F D : Frame} : StockLazyShellLocal.Handle R k F → Mount k F D →
      Env (Code R k) k C D → BadResult R k C

def nextBad {R : Root} {k : Nat} {C : Frame} (hk : 1 < k) (q : Cmd (Code R k) k C)
    (old : badRoof (bracket C) = true) : BadResult R k C :=
  match next hk q with
  | .act a =>
    let s := a.badSuccessor old
    .step s.1 s.2.1 s.2.2
  | .pending p => .pending p
  | .guard u m g => .guard u m g
  | .uncompiled p m g => .planError p m g

def Pending.resume {R : Root} {k : Nat} {C : Frame} (p : Pending R k C)
    {policy : Kit} (answer : StockPreparedReady.Installed p.leaf.seal policy p.original) :
    Cmd (Code R k) k C :=
  .exec (p.mount.install (.ready (Eq.mp (congrArg (fun n => StockReadyAll.SourceTree n p.original) p.leaf.exactHeight) answer.machine.typed))) p.env

def Pending.attempt {R : Root} {k : Nat} {C : Frame} (p : Pending R k C) (policy : Kit) :
    Option (Cmd (Code R k) k C) :=
  (StockPreparedReady.prepareStart p.leaf.seal policy p.original p.leaf.exactRoof).map p.resume

theorem Pending.attempt_exact {R : Root} {k : Nat} {C : Frame} (p : Pending R k C)
    (policy : Kit) (q : StockPreparedReady.Installed p.leaf.seal policy p.original)
    (selected : StockPreparedReady.prepareStart p.leaf.seal policy p.original p.leaf.exactRoof = some q) :
    p.attempt policy = some (p.resume q) := by simp only [Pending.attempt,selected,Option.map_some]

theorem actual_bad_play {R : Root} {k : Nat} {C : Frame} {a b : E} {n : Nat}
    (hk : 1 < k) (p : Cell (Code R k) k C (pos a)) (q : Cell (Code R k) k C (neg b))
    (z : StockReadyMath.Zig StockReadyMath.rootBeta a b n) (old : badRoof (bracket C) = true) :
    let s := (StockLazyUnifiedPlay.playStep (sourceScopes R k) p q z).badSuccessor old
    nextBad hk (.play p q z) old = .step s.1 s.2.1 s.2.2 := rfl

#print axioms StockLazyUnifiedPlay.badSuccessorPicture
#print axioms Pending.resume
end StockLazyUnifiedFront
