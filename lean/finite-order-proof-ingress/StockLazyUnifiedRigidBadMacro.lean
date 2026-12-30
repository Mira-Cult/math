
import StockLazyUnifiedRigidBadSeed

set_option warningAsError true

namespace Aperture.Tier.RigidLazyCompiler
open RichGentzen.Signed StockIndexedCutTree
open Aperture.Pure (extend)
open Aperture.Pure.Oracle (Data)
open StockArithmeticTerminal (bad badRoof badCons)
open StockLazyUnifiedCell (Cell)
open StockLazyUnifiedFront (Code next nextBad revealHead sourceScopes)
open StockLazyUnifiedPlay (newRole)

theorem pendingBadPair {root : StockTheoryLeafEnvelope.Root} {k : Nat} (hk : 1 < k)
    {C F : Frame} {a b : Form} {l r src focus : Role}
    (u : Code root k F)
    (L : Code root k (⟨l,neg a⟩::F)) (R : Code root k (⟨r,neg b⟩::F))
    (err : Read F src (neg (.conj a b))) (seat : Read C focus (neg (.conj a b)))
    (known : revealHead hk u = .rule (.andF a b l r err L R))
    (g : CEnv root k C F) (owner : g.read err = .neutral seat) (old : badRoof (bracket C) = true) :
    nextBad hk (.exec u g) old =
      .step C (.play (.pair (.clos L g) (.clos R g)) (.neutral seat)
        (.nil (RichGentzen.E.conj a b))) old := by
  have p : next hk (.exec u g) = .act (.go (.play (.pair (.clos L g) (.clos R g))
      (.neutral seat) (.nil (RichGentzen.E.conj a b)))) := by
    simp only [next,known,StockLazyUnifiedCommand.exec,owner]
  simp only [nextBad,p,StockLazyUnifiedPlay.Action.badSuccessor]

theorem selectedBeta {root : StockTheoryLeafEnvelope.Root} {k : Nat} (hk : 1 < k)
    {C F : Frame} {a : Form} {l focus : Role}
    (L : Code root k (⟨l,neg a⟩::F)) (q : Read C focus (neg a))
    (g : CEnv root k C F) (old : badRoof (bracket C) = true) :
    nextBad hk (.play (.clos L g) (.neutral q) (.nil a)) old =
      .step C (.exec L (.cons (.castN (.nil a) (.neutral q)) g)) old := rfl

theorem badRightRunIngress {F : Frame} {a b : Form} {src l r : Role}
    (q : Read F src (neg (.conj a b)))
    (L : Body (⟨l,neg a⟩::F)) (R : Body (⟨r,neg b⟩::F))
    (ρ σ : Env) (owner : ρ q.slot = badSeat (.conj a b) σ) (choice : bad b = true) :
    Ingress 20 (.run (andR q L R).1 ρ)
      (.run (rightBody (a:=a) R).1 (extend (badSeat b σ) (extend (.clos L.1 ρ) ρ))) := by
  have e := exactBadPairIngress q L R ρ σ owner
  simp only [choice,ite_true] at e
  exact e.thenDo (callIngress _ _ _)

theorem badLeftRunIngress {F : Frame} {a b : Form} {src l r : Role}
    (q : Read F src (neg (.conj a b)))
    (L : Body (⟨l,neg a⟩::F)) (R : Body (⟨r,neg b⟩::F))
    (ρ σ : Env) (owner : ρ q.slot = badSeat (.conj a b) σ) (choice : bad b = false) :
    Ingress 20 (.run (andR q L R).1 ρ) (.run L.1 (extend (badSeat a σ) ρ)) := by
  have e := exactBadPairIngress q L R ρ σ owner
  simp only [choice,Bool.false_eq_true,ite_false] at e
  exact e.thenDo (callIngress _ _ _)

theorem rightThinningRead {F : Frame} {a b : Form} {l : Role} (L : Body (⟨l,neg a⟩::F))
    (ρ : Env) (arg : Data) (j : Nat) :
    (extend arg (extend (.clos L.1 ρ) ρ))
      ((((weaken (layout F) (P (V a))).push (N (V b))).slot) j) = (extend arg ρ) j := by
  cases j <;> rfl

#print axioms pendingBadPair
#print axioms selectedBeta
#print axioms badLeftRunIngress
#print axioms badRightRunIngress
#print axioms rightThinningRead
end Aperture.Tier.RigidLazyCompiler
