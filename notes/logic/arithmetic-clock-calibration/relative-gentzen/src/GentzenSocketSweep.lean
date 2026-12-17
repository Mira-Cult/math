import GentzenSocketInternal

/-! A single structural sweep strips one rank of mixed cuts. The recursive splice method is not called by this sweep. -/
namespace Gentzen.Reducer.Mix
open Z3Source
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000
set_option pp.proofs false

variable {D b i j n : Nat} {w : World} {X Y : World → Type}

def rate (b : Nat) := grow (scale (reserve fixedFee) b)

def row : Nat → Nat
  | 0 => 1
  | n+1 => rate (row n)

theorem toRate (b : Nat) : grow b ≤ rate b := growMono (by unfold scale; omega)

theorem rowMono (h : i ≤ j) : row i ≤ row j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step n _ ih =>
    rw [row]
    exact Nat.le_trans ih (Nat.le_trans (grows _) (toRate _))

def rehead (u : Head (D+1) w.c) (h : u.here w) (v : Kids w (Pending D b) u.arms) :
    Ticket D (rate b) w := by
  cases u with
  | @pending a s z =>
    by_cases t : rk a < D
    · exact (postpone s t (v.1 ()) (v.2 ())).widen (toRate _)
    exact (invoke (sweepMethod D) s z (v.1 ()) (v.2 ())).widen (grows _)
  | identity a => exact (construct (D:=D) (b:=b) (w:=w) (.identity a) h v).widen (toRate _)
  | left t => exact (construct (D:=D) (b:=b) (w:=w) (.left t) h v).widen (toRate _)
  | right t => exact (construct (D:=D) (b:=b) (w:=w) (.right t) h v).widen (toRate _)
  | fixed t => exact (construct (D:=D) (b:=b) (w:=w) (.fixed t) h v).widen (toRate _)
  | name s a => exact (construct (D:=D) (b:=b) (w:=w) (.name s a) h v).widen (toRate _)

def sweep : {n : Nat} → {w : World} → Der (D+1) n w → Ticket D (row n) w
  | 0, _, p => nomatch (show Empty from p)
  | n+1, w, p =>
    let t : Layer (D+1) (Der (D+1) n) w := p
    rehead t.head t.here
      (mapKids (w:=w) (X:=Der (D+1) n) (Y:=Pending D (row n))
        (fun x _ => sweep (n:=n) x) _ t.kids)
termination_by structural n => n

def dropRank (x : Ticket (D+1) b w) : Ticket D (b + row b) w :=
  let y := sweep x.proof
  have z := rowMono x.depth
  ⟨y.height,y.proof,.thenDo x.bill y.bill,
    Nat.add_le_add x.paid (Nat.le_trans y.paid z),
    Nat.le_trans (Nat.le_trans y.size z) (Nat.le_add_left _ _)⟩

end Gentzen.Reducer.Mix

#print axioms Gentzen.Reducer.Mix.rehead
#print axioms Gentzen.Reducer.Mix.sweep
#print axioms Gentzen.Reducer.Mix.dropRank
