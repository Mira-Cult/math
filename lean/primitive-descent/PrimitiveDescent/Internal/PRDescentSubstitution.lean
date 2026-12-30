import PrimitiveDescent.Internal.PRDescentAtomWalk
import PrimitiveDescent.Internal.PRDescentBoolWalk
import PrimitiveDescent.Internal.PRDescentQuantWalk

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source
open Aperture.KB (pack)

theorem belowAll (g : Nat) (s : SortTy) (a : Fm) : Below g s a := by
  induction a with
  | bot => intro x ns e r l u; exact botTransport
  | eq => intro x ns e r l u; exact eqTransport
  | mem => intro x ns e r l u; exact memTransport
  | neg _ i => intro x ns e r l u; exact negTransport i
  | imp _ _ i j => intro x ns e r l u; exact impTransport i j
  | and _ _ i j => intro x ns e r l u; exact andTransport i j
  | or _ _ i j => intro x ns e r l u; exact orTransport i j
  | all _ _ i => intro x ns e r l u; exact allTransport i
  | ex _ _ i => intro x ns e r l u; exact exTransport i

def congrP (G S X I N F R L U : E) :=
  run transport.walk (four X) (pair X (frameP G S I N F R L U))

variable {G S X I N F R L U : E} {z i e r l j : Nat}
    {s : SortTy} {a : Fm} {ns : List Nat} {u : Source.E g}

theorem congrSpec (hg : unary G z = g) (hs : unary S z = s.level)
    (ha : unary X z = form a) (hi : unary I z = i)
    (hn : unary N z = pack ns) (he : unary F z = e) (hr : unary R z = r) (hl : unary L z = l)
    (hu : unary U z = prog (u (l + Source.sink (.set s) i a))) :
    unary (congrP G S X I N F R L U) z = dest g s a i ns e r l u := by
  have v := frameSpec (a:=a) (u:=u) hg hs hi hn he hr hl hu
  exact runSpec (belowAll g s a i ns e r l u) (by simp only [clock_code,ha])
    (by rw [Aperture.Code.pairEq,v,ha])

def substP (G T X N L H U : E) :=
  let spec := feed (right (describe X)) (bind (feed (tick (inc L) H)
    (bind (feed (idx 1) (tick (plus2 L) U)))))
  let k := delay T (constant 0) X
  let w := congrP G (one pred T) X (constant 0) N L (inc L) (plus2 L)
    (tick (add (plus2 L) k) U)
  chooseZero T spec (feed (bind (feed (bind w) (symP (one pred T) (idx 0)))) (tick L H))

theorem substSpec (hg : unary G z = g) (hs : unary S z = s.level)
    (ha : unary X z = form a) (hn : unary N z = pack ns)
    (hl : unary L z = l) (he : unary F z = e) (hu : unary U z = j) :
    unary (substP G S X N L F U) z = prog (Source.substAt s a (liftNs g ns)
      (Source.slot e) (Source.slot j) l) := by
  simp only [substP,Aperture.Code.zeroEq,hs]
  cases s with
  | nat =>
    exact feedSpec (stabSpec g ha l) (bindSpec (feedSpec (tickSpec g (incr hl) he)
      (bindSpec (feedSpec (slotAt g z (l+2) l 1 (by omega)) (tickSpec g (incr (incr hl)) hu)))))
  | set t =>
    have h : unary (one pred S) z = t.level := by simp [clock_code,hs,SortTy.level]
    have d := delaySpec hs (Aperture.Code.constEq 0 z) ha
    have q := congrSpec (u:=Source.slot j) hg h ha (Aperture.Code.constEq 0 z) hn hl
      (incr hl) (incr (incr hl)) (tickSpec g (more (incr (incr hl)) d) hu)
    have w := symSpec (v:=Source.slot l) (l:=l+1) h (slotAt g z (l+1) l 0 (by omega))
    exact feedSpec (bindSpec (feedSpec (bindSpec q) w)) (tickSpec g hl he)

#print axioms congrSpec
#print axioms substSpec

end Aperture.Graded.PrimitiveDescent.Walk