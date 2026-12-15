import Z2DonorPhysicalMask
import Z2InitialHeading93Exact

namespace Z2DonorLastFence
open Z2CanonicalCut Z2HeadingCount93Exact Z2DonorPhysicalMask Z2DonorMaskWord

def retainedWord (t : Int→Nat) (c d : Int) := window t (c+1) (d-1-c).toNat
def inputBody (t : Int→Nat) (a : Nat→Int) (i : Nat) :=
  window t (a i+1) (a (i+1)-(a i+1)).toNat

theorem stripWindow (t : Int→Nat) (h : Int) (n z : Nat)
    (eq : ∀ x,h≤x→x<h+(n:Int)→t x=z) :
    window t h n=List.replicate n z := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    simp only [window,List.replicate_succ]
    rw [eq h (by omega) (by omega),ih (h+1) (fun x lo hi=>eq x (by omega) (by omega))]

theorem oldLast (t : Int→Nat) (a : Nat→Int) (w i : Nat) (d : Int)
    (g : NonWarmCut t a w i d) :
    inputBody t a i = retainedWord t (a i) d ++ 3::List.replicate (a (i+1)-(d+1)).toNat 2 := by
  let c := a i
  let endAt := a (i+1)
  let n := (d-1-c).toNat
  let r := (endAt-(d+1)).toNat
  have gLe : endAt≤a w := by
    by_cases eq : i+1=w
    · simp [endAt,eq]
    · exact Int.le_of_lt (g.layout.order _ _ (by have := g.index; omega) (by omega))
  have h0 : c<d := g.above
  have h1 : d<endAt := g.below
  have d0 : c+1+(n:Int)=d := by dsimp [n]; omega
  have er : (endAt-(c+1)).toNat=n+(r+1) := by dsimp [n,r]; omega
  have clear : window t (d+1) r=List.replicate r 2 :=
    stripWindow t (d+1) r 2 (by
      intro x lo hi
      have xe : x<endAt := by dsimp [r] at hi; omega
      rcases g.layout.body i g.index x (by omega) xe with two|three
      · exact two
      · exact (g.lastR x (by omega) (by omega) three).elim)
  change window t (c+1) (endAt-(c+1)).toNat =
    window t (c+1) n++3::List.replicate r 2
  rw [er,winMeet,d0]
  simp [window,g.r,clear]

theorem countWindow (t : Int→Nat) (h : Int) (n z : Nat) :
    (window t h n).count z=((List.range n).filter (fun j : Nat => t (h+(j:Int))==z)).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [windowSnoc,List.count_append,List.range_succ,List.filter_append,List.length_append,ih]
    by_cases eq : t (h+(n:Int))=z <;> simp [eq]

theorem prefixXs (t : Int→Nat) (c d : Int) :
    (retainedWord t c d).count 2=(offsets t c d).length := by
  unfold retainedWord offsets
  rw [countWindow,show d-1-c=d-(c+1) by omega]

theorem rodsEq (w : List Nat) : rods w=w.count 3 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases ex:x=3
    · subst x; simp [rods,ih,Nat.add_comm]
    · simp [rods,ih,ex]

#print axioms oldLast
#print axioms prefixXs
#print axioms rodsEq
end Z2DonorLastFence
