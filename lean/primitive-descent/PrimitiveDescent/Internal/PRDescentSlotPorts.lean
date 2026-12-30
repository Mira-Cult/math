import PrimitiveDescent.Internal.PRDescentFold
import PrimitiveDescent.Internal.PRDescentQuantWalk

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Aperture.KB (pack)
open Z3Source
variable {x y i : E} {z l j : Nat} {ns : List Nat} {t : SortTy}

def ref (xs : List Nat) (k : Nat) := xs[k]?.getD 0
def move (xs : List Nat) (k : Nat) := ref xs k :: xs.eraseIdx k

theorem fetch (g : Nat) (xs : List Nat) (k : Nat) :
    Source.get (liftNs g xs) k = Source.slot (ref xs k) := by
  unfold Source.get Source.outside liftNs ref
  rw [List.getElem?_map]
  cases xs[k]? <;> rfl

theorem front (g : Nat) (xs : List Nat) :
    Source.front (liftNs g xs) = Source.slot (ref xs 0) := fetch _ _ _

theorem moveFocus (g : Nat) (xs : List Nat) (k : Nat) :
    Source.focus k (liftNs g xs) = liftNs g (move xs k) := by
  rw [Source.focus,fetch]
  simp only [move,liftNs,List.map_cons]
  apply congrArg (List.cons _)
  induction k generalizing xs with
  | zero => cases xs <;> rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons x xs => exact congrArg (List.cons (Source.slot x)) (ih xs)

theorem tailNs (g : Nat) (xs : List Nat) :
    (liftNs g xs).tail = liftNs g xs.tail := by cases xs <;> rfl
theorem pushNs (g m : Nat) (xs : List Nat) :
    Source.slot m :: liftNs g xs = liftNs g (m::xs) := rfl

def focusP (i x : E) := consCode (entry x i) (update (constant 0) i x)
def frontP (l x : E) := pick l x (constant 0)
def firstP (x : E) := entry x (constant 0)

theorem focusPSpec (h : unary i z = j) (k : unary x z = pack ns) :
    unary (focusP i x) z = pack (move ns j) := by
  rw [focusP,Aperture.Code.consEq,atSpec k h,updateSpec (Aperture.Code.constEq 0 z) h k,eraseAux]
  rfl

theorem frontPSpec (g : Nat) (h : unary i z = l) (k : unary x z = pack ns) :
    unary (frontP i x) z = prog (Source.front (liftNs g ns) l) :=
  pickSpec g h k (Aperture.Code.constEq _ _)

theorem firstPSpec (k : unary x z = pack ns) :
    unary (firstP x) z = ref ns 0 := atSpec k (Aperture.Code.constEq _ _)

theorem prepend (h : unary x z = l) (k : unary y z = pack ns) :
    unary (consCode x y) z = pack (l::ns) := by rw [Aperture.Code.consEq,h,k];rfl

def ports (g : Nat) (n a b : List Nat) (l : Nat) :=
   encode g (encode (pack n) (encode (pack a) (encode (pack b) l)))
def portsP (G N A B L : E) :=
   pair G (pair N (pair A (pair B L)))
def grade (e : E) := left e
def nums (e : E) := left (right e)
def ants (e : E) := left (right (right e))
def succs (e : E) := left (right (right (right e)))
def level (e : E) := right (right (right (right e)))

theorem portsSpec {G N A B L : E} {n a b : List Nat}
    (hg : unary G z = g) (hn : unary N z = pack n) (ha : unary A z = pack a)
    (hb : unary B z = pack b) (hl : unary L z = l) :
    unary (portsP G N A B L) z = ports g n a b l := by
  simp only [ports,portsP,clock_code,hg,hn,ha,hb,hl]

theorem takePorts {n a b : List Nat} (h : unary x z = ports g n a b l) :
    unary (grade x) z = g ∧ unary (nums x) z = pack n ∧
    unary (ants x) z = pack a ∧ unary (succs x) z = pack b ∧ unary (level x) z = l := by
  simp only [grade,nums,ants,succs,level,ports,h,clock_code,and_self]

#print axioms moveFocus
#print axioms focusPSpec

end Aperture.Graded.PrimitiveDescent.Walk