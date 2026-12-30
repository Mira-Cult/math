import PrimitiveDescent.Internal.PRDescentRoute

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source
open Aperture.KB (pack)

def runBody (g : Nat) (c : Ctx) (p : Pf) (n a b : List Nat) (l : Nat) :=
  Source.fold c p (liftNs g n) (liftNs g a) (liftNs g b) l

def Compiled (g : Nat) (c : Ctx) (p : Pf) :=
  ∀ (n a b : List Nat) (l : Nat),
    Eval emitter.walk (encode (proof p) (ports g n a b l))
      (prog (runBody g c p n a b l)) (fuel (proof p))

theorem headNs (g : Nat) (a b : List Nat) :
    Source.front (liftNs g a) :: liftNs g b = liftNs g (ref a 0::b) := by rw [front];rfl

theorem expandAllR (g : Nat) (c : Ctx) (s : SortTy) (a : Fm) (q : Seq) (p : Pf)
    (N L R : List Nat) (l : Nat) :
    runBody g c (.allR s a q p) N L R l = .feed (Source.front (liftNs g R) l)
      (.bind (.feed (Source.stability a (raiseL s l)) (.bind
        (runBody g (c.push s) p (raiseNs s l N) L (raiseL s l::R.tail) (raiseL s l+1))))) := by
  cases s <;> simp only [runBody,Source.fold,Source.absAt,Source.extend,Source.poly,
    Source.lam,Source.app,tailNs,pushNs,raiseL,raiseNs]

theorem expandExL (g : Nat) (c : Ctx) (s : SortTy) (a : Fm) (q : Seq) (p : Pf)
    (N L R : List Nat) (l : Nat) :
    runBody g c (.exL s a q p) N L R l = .feed (Source.front (liftNs g L) l)
      (.bind (.bind
        (runBody g (c.push s) p (raiseNs s l N) (raiseL s l::L.tail) R (raiseL s l+1)))) := by
  cases s <;> simp only [runBody,Source.fold,Source.absAt,Source.extend,Source.poly,
    Source.lam,Source.app,tailNs,pushNs,raiseL,raiseNs]

#print axioms expandAllR

end Aperture.Graded.PrimitiveDescent.Walk