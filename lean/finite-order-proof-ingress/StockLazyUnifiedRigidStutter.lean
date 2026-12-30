
import StockLazyUnifiedRigidRepresent
import SourceProofTransport.Lazy.StockLazyUnifiedRigidRibbon
import SourceProofTransport.Lazy.StockLazyUnifiedAdminDebtCore

set_option warningAsError true

namespace Aperture.Tier.RigidLazyCompiler
open RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell (Cell)
open StockLazyUnifiedFront (Code revealHead)
open StockLazyUnifiedCommand (Cmd)
open StockLazyUnifiedAdminDebt (command cell)

inductive ZeroMove {root : Root} {k : Nat} (hk : 1 < k) :
    {C D : Frame} → Cmd (Code root k) k C → Cmd (Code root k) k D → Prop where
  | thin {C F D : Frame} {u : Code root k F} {v : Code root k D}
      (m : ThinMap F D) (g : CEnv root k C F) :
      revealHead hk u = .rule (.thin m v) →
      ZeroMove hk (.exec u g) (.exec v (g.pull m))
  | notF {C F : Frame} {a : Form} {r seat : Role}
      {u : Code root k F} {v : Code root k (⟨r,pos a⟩::F)}
      (p : Read F seat (neg (.neg a))) (g : CEnv root k C F) :
      revealHead hk u = .rule (.notF a r p v) →
      ZeroMove hk (.exec u g) (.exec v (.cons (.posOut (g.read p)) g))
  | play {C D : Frame} {a b x y : Form} {n m : Nat}
      {p : Cell (Code root k) k C (pos a)} {q : Cell (Code root k) k C (neg b)}
      {u : Cell (Code root k) k D (pos x)} {v : Cell (Code root k) k D (neg y)}
      (z : StockReadyMath.Zig StockReadyMath.rootBeta a b n)
      (w : StockReadyMath.Zig StockReadyMath.rootBeta x y m) :
      cell u + cell v < cell p + cell q → ZeroMove hk (.play p q z) (.play u v w)

def StutterBound {root : Root} {k : Nat} (hk : 1 < k) {C : Frame}
    (c : Cmd (Code root k) k C) (n : Nat) : Prop :=
  match c with
  | .exec u _ => Uses hk n u
  | _ => command c ≤ n

theorem nextCompilerFuel {root : Root} {k : Nat} {hk : 1 < k} {C D : Frame}
    {c : Cmd (Code root k) k C} {d : Cmd (Code root k) k D}
    (step : ZeroMove hk c d) {n : Nat} (owned : StutterBound hk c n) :
    ∃ m, m < n ∧ StutterBound hk d m := by
  cases step with
  | thin mp g h =>
    cases n with
    | zero => contradiction
    | succ n =>
      refine ⟨n,by omega,?_⟩
      unfold StutterBound Uses at owned ⊢
      dsimp only at owned ⊢
      rw [compileKnown hk _ _ _ h] at owned
      exact Option.isSome_of_isSome_bind (by simpa only [withHead,Option.bind_eq_bind] using owned)
  | notF mp g h =>
    cases n with
    | zero => contradiction
    | succ n =>
      refine ⟨n,by omega,?_⟩
      unfold StutterBound Uses at owned ⊢
      dsimp only at owned ⊢
      rw [compileKnown hk _ _ _ h] at owned
      exact Option.isSome_of_isSome_bind (by simpa only [withHead,Option.bind_eq_bind] using owned)
  | play z w h =>
    refine ⟨_,Nat.lt_of_lt_of_le h owned,Nat.le_refl _⟩

theorem execStutterNeverCalls {root : Root} {k : Nat} {hk : 1 < k} {C F D : Frame}
    {u : Code root k F} {g : CEnv root k C F} {d : Cmd (Code root k) k D}
    (step : ZeroMove hk (.exec u g) d) :
    ∃ (F' : Frame) (v : Code root k F') (f : CEnv root k D F'), d = .exec v f := by
  cases step <;> exact ⟨_,_,_,rfl⟩

#print axioms nextCompilerFuel
#print axioms execStutterNeverCalls
end Aperture.Tier.RigidLazyCompiler
