import Stair28.Restart

namespace Stair28
open TMLib.Generic
open Geometry (LR)

def Data (q : List Ink) : Prop := ∀ x ∈ q, x=X ∨ x=P
def Pay (x : Ink) : State := if x=X then FX else FU
def Loan (x : Ink) : Ink := if x=X then G else P
def Paint (y : Ink) : Ink := if y=P then U else y
def Repair (y : Ink) : Ink := if y=U then P else y
def EmptyPay (x : Ink) : Ink := if x=X then P else G

theorem fetch_borrow {x : Ink} (hx : x=X ∨ x=P) :
    trans FETCH x = a (Loan x) .left (Pay x) := by rcases hx with rfl|rfl <;> rfl

theorem fly_paint {x y : Ink} (hx : x=X ∨ x=P) (hy : y=X ∨ y=P) :
    trans (Pay x) y = a (Paint y) .left (Pay x) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rfl

theorem fly_funded {x : Ink} (hx : x=X ∨ x=P) :
    trans (Pay x) B = a x .right RESTORE := by rcases hx with rfl|rfl <;> rfl

theorem fly_unfunded {x : Ink} (hx : x=X ∨ x=P) :
    trans (Pay x) G = a (EmptyPay x) .right RESTORE := by rcases hx with rfl|rfl <;> rfl

theorem end_borrow {x : Ink} (hx : x=X ∨ x=P) :
    trans RESTORE (Loan x) = a x .left FETCH := by rcases hx with rfl|rfl <;> rfl

theorem paint_colors (D : List Ink) (d : Data D) :
    ∀ y ∈ D.map Paint, y=X ∨ y=U := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  rcases d _ hx with rfl|rfl <;> decide

theorem paint_return {s : State} (hs : s = RESTORE ∨ s = HIGH)
    {y : Ink} (hy : y=X ∨ y=U) : trans s y = a (Repair y) .right s := by
  rcases hs with rfl|rfl <;> rcases hy with rfl|rfl <;> rfl

theorem unpaint (D : List Ink) (d : Data D) : (D.map Paint).map Repair=D := by
  induction D with
  | nil => rfl
  | cons y ys ih =>
    have h : Repair (Paint y)=y := by
      rcases d y (by simp) with rfl|rfl <;> rfl
    have d' : Data ys := fun z hz => d z (List.mem_cons_of_mem _ hz)
    simp [h,ih d']

/-- Each actually crossed P has been painted U. A return can repair X/U
but cannot mistake a corridor delimiter for the retained true P borrower. -/
theorem restore_corridor (s : State) (hs : s=RESTORE ∨ s=HIGH)
    (h : Int) (D l r : List Ink) (d : Data D) :
    Path ⟨s,h,l,(D.map Paint).reverse++r⟩ (off D.length)
      ⟨s,h+D.length,D++l,r⟩ := by
  have sw := Path.scanR s Repair (D.map Paint).reverse r l h
    (by intro y hy; exact paint_return hs (paint_colors D d y (by simpa using hy)))
  simpa only [off,List.length_reverse,List.length_map,List.map_reverse,List.reverse_reverse,unpaint D d] using sw

theorem finish_flight (h : Int) (D bank r : List Ink) (x emitted : Ink)
    (hx : x=X ∨ x=P) (d : Data D) :
    Path ⟨RESTORE,h,emitted::bank,(D.map Paint).reverse++Loan x::r⟩ (off (D.length+1))
      (LAt FETCH (h+D.length-1) (D++emitted::bank) (x::r)) := by
  have sw := restore_corridor RESTORE (Or.inl rfl) h D (emitted::bank) (Loan x::r) d
  have arm := Path.one_L (h:=h+D.length) (l:=D++emitted::bank) (r:=r) (end_borrow hx)
  have complete := sw.append arm
  have hh : off D.length ++ [false] = off (D.length+1) := by
    rw [← off_sum]
    rfl
  rw [hh] at complete
  exact complete

/-- Reusable departure and repayment with the actual stopping arm supplied.
No tape color, clock, or endpoint is guessed in this lemma. -/
theorem roundtrip (h : Int) (D bank r : List Ink) (x stop emitted : Ink)
    (hx : x=X ∨ x=P) (d : Data D) (turn : trans (Pay x) stop = a emitted .right RESTORE) :
    Path ⟨FETCH,h,D++stop::bank,x::r⟩ (off (2*D.length+3))
      (LAt FETCH (h-1) (D++emitted::bank) (x::r)) := by
  have sw := Path.scanL (Pay x) Paint D (stop::bank) (Loan x::r) (h-1)
    (by intro y hy; exact fly_paint hx (d y hy))
  have sw' : Path (LAt (Pay x) (h-1) (D++stop::bank) (Loan x::r)) (off D.length)
    ⟨Pay x,h-1-D.length,bank,stop::(D.map Paint).reverse++Loan x::r⟩ := by
    simpa only [off,lat_cons,List.cons_append] using sw
  have tail := finish_flight (h-1-D.length+1) D bank r x emitted hx d
  have hh : h-1-(D.length:Int)+1+D.length-1=h-1 := by omega
  rw [hh] at tail
  have pay := Path.then_R turn tail
  have p := Path.then_L (fetch_borrow hx) (sw'.append pay)
  simpa only [lat_cons,←off_succ,off_sum,show D.length+(D.length+1+1)+1=2*D.length+3 by omega] using p

theorem funded (h : Int) (D bank r : List Ink) (x : Ink) (hx : x=X ∨ x=P) (d : Data D) :
    Path ⟨FETCH,h,D++B::bank,x::r⟩ (off (2*D.length+3))
      (LAt FETCH (h-1) (D++x::bank) (x::r)) :=
  roundtrip h D bank r x B x hx d (fly_funded hx)

theorem unfunded (h : Int) (D bank r : List Ink) (x : Ink) (hx : x=X ∨ x=P) (d : Data D) :
    Path ⟨FETCH,h,D++G::bank,x::r⟩ (off (2*D.length+3))
      (LAt FETCH (h-1) (D++EmptyPay x::bank) (x::r)) :=
  roundtrip h D bank r x G (EmptyPay x) hx d (fly_unfunded hx)

/-- A successful comparator test visits the real adjacent O and pays exactly
one of its physical loan cells; it uses the actual G borrower on return. -/
theorem compare_pay (h : Int) (D past r : List Ink) (d : Data D) :
    Path ⟨FETCH,h,D++O::past,X::r⟩ (off (2*D.length+3))
      (LAt FETCH (h-1) (D++X::past) (X::r)) :=
  roundtrip h D past r X O X (Or.inl rfl) d rfl

end Stair28
