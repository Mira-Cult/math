import StockD4CodeThin
import StockModelInferTableAt

/-! Bounded two-index zero test in arbitrary PRA models. This gives a literal
PR formula for parallel finite inference heaps, not meta-level universal
quantification as an induction predicate. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4ModelMatrix
open Bridge Code StockSponsor.PRA
open StockD4CodeThin (none_iff)
open StockIndexedUnifiedPRTableAt (three)
open StockModelInferTableAt (at_three)
variable {M : Type} [Ops M] [Model M]

def cursor (q : PR 3) : PR 2 :=
  three q (one first (.proj 1)) (.proj 0) (one second (.proj 1))

def row (q : PR 3) : PR 2 :=
  two (firstBadPR (cursor q)) (one first (.proj 1))
    (pair (.proj 0) (one second (.proj 1)))

def scan (q : PR 3) : PR 3 :=
  two (firstBadPR (row q)) (.proj 0) (pair (.proj 1) (.proj 2))

theorem cursor_exact (q : PR 3) (i j e : M) :
    at2 (cursor q) j (pairN i e) = at3 q i j e := by
  unfold at2 cursor
  rw [at_three,oneE,oneE,Equations.proj,Equations.proj,fE,gE]
  change at3 q (F (pairN i e)) j (G (pairN i e)) = _
  rw [fstPair,sndPair]

theorem row_exact (q : PR 3) (i w e : M) :
    at2 (row q) i (pairN w e) = at2 (firstBadPR (cursor q)) w (pairN i e) := by
  let v := push i (push (pairN w e) Fin.elim0)
  have v0 : v 0 = i := rfl
  have v1 : v 1 = pairN w e := rfl
  change eval (row q) v = _
  unfold row
  rw [twoE,oneE,pairE,oneE,Equations.proj,Equations.proj,v0,v1,fE,gE,fstPair,sndPair]

theorem scan_exact (q : PR 3) (h w e : M) :
    at3 (scan q) h w e = at2 (firstBadPR (row q)) h (pairN w e) := by
  let v := push h (push w (push e Fin.elim0))
  have v0 : v 0 = h := rfl
  have v1 : v 1 = w := rfl
  have v2 : v 2 = e := rfl
  change eval (scan q) v = _
  unfold scan
  rw [twoE,pairE,Equations.proj,Equations.proj,Equations.proj,v0,v1,v2]

theorem all (q : PR 3) (h w e : M) :
    at3 (scan q) h w e = Z ↔ ∀ i j : M, i <ₚ h → j <ₚ w → at3 q i j e = Z := by
  rw [scan_exact,none_iff]
  constructor
  · intro h0 i j hi hj
    have p := h0 i hi
    rw [row_exact,none_iff] at p
    have o := p j hj
    rw [cursor_exact] at o
    exact o
  · intro good i hi
    rw [row_exact,none_iff]
    intro j hj
    rw [cursor_exact]
    exact good i j hi hj

#print axioms all
end Aperture.PRA.StockD4ModelMatrix
