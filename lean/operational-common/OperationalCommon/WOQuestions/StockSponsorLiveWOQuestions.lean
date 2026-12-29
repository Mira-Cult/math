import PaidScripts.Graph.History


/-!
**Search terms** · literal subordinate reserve | realize a sequence of
arbitrary answer digits at actual .ask boundaries without counting
different spellings of the same control. Width d+2, any grade.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)


namespace Reserve
open Graph (GState GBox GOp follow follow_append)
open KB (Word before)
variable {g d n i j a h : Nat} {l : List GBox} {x y : GBox} {r w : Word}

def fence (d : Nat) (b : Bool) (x : GBox) := Graded.Box.guard d (.shift 0) b x
def gate (d : Nat) (f : GBox) :=
  fence (d+1) false (fence (d+1) false (Graded.wrap (d+2) (.tag 0 0 (.gate f))))
def payload (d p : Nat) (l : List GBox) :=
  fence (d+1) true (fence (d+1) true (Graded.wrap (d+2) (.clos p l)))

def keep (d : Nat) (b : Bool) : GOp := .transport d (.shift 0) b
def extra (d : Nat) : List GOp := [keep (d+1) false,keep d true,keep d true,keep (d+1) false]
def fold (d : Nat) (x : GBox) :=
  fence (d+1) false (fence d true (fence d true (fence (d+1) false x)))

def after (d : Nat) (b : Bool) : List GOp :=
  if b then extra d ++ [.observe] else [.observe]
def saved (d : Nat) (b : Bool) (x : GBox) := if b then fold d x else x
def padding (b : Bool) : Word := if b then [0,0,0,0] else []

def fromBuild (d p : Nat) (l : List GBox) (x : GBox) (b : Bool) : GState :=
  .run x (.build p l :: after d b)
def atQuestion (d p : Nat) (l : List GBox) (b : Bool) : GState :=
  let f := payload d p l
  .run (saved d b (gate d f)) [.ask f]

def expose (j : Nat) (b : Bool) : Word :=
  [2,5*j,0,1,0,0,0,0,0] ++ padding b ++ [0]

def value (d a : Nat) : GBox :=
  fence (d+1) true (fence d false (fence d false
    (fence (d+1) true (Graded.wrap (d+2) (.num a true)))))

def enter : Word := [0,0,0,0,0]

theorem read (g d p a : Nat) (l : List GBox) (b : Bool) :
    follow g (d+2) (atQuestion d p l b) (a::enter) = some
      (fromBuild d p (value d a :: l) (value d a) true) := rfl

def Old (d j : Nat) (l : List GBox) := l[j]? = some (Graded.wrap (d+2) .dot)

theorem Old.next (e : Old d j l) (x : GBox) : Old d (j+1) (x::l) := e

theorem Old.pick (g p : Nat) (x : GBox) (k : List GOp) (e : Old d j l) :
    Graded.step (Graded.clock g (d+2)) x k (5*j) (.build (p+1) l) =
    .run (Graded.wrap (d+2) .dot) k := by
  have b : j < l.length := (List.getElem?_eq_some_iff.mp e).choose
  have h : 5*j % 5 = 0 := by omega
  have q : 5*j / 5 % l.length = j := by rw [show 5*j / 5 = j by omega,Nat.mod_eq_of_lt b]
  unfold Old at e
  simp only [Graded.step,Graded.clock,h,q,Graded.pick,e]

theorem exposeAt (g p : Nat) (x : GBox) (b : Bool) (e : Old d j l) :
    follow g (d+2) (fromBuild d (p+2) l x b) (expose j b) =
    some (atQuestion d p l b) := by
  change follow g (d+2) (.run x (.build (p+1) l :: .second (p+1) l :: after d b))
    (5*j :: 0 :: 1 :: 0 :: 0 :: 0 :: 0 :: 0 :: (padding b ++ [0])) = _
  rw [follow,e.pick]
  cases b <;> rfl

#print axioms read
#print axioms exposeAt

end Reserve

end StockSponsor.Live.WOEditor
